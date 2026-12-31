title: Face-to-face evacuation on a line: the ratio 9 is optimal for every team
family: evacuation
variant: line-f2f
order: 3
nav: Face-to-face evacuation on a line
summary: Robots of speed at most 1 start together on a line and must all reach an exit at an unknown distance d ≥ 1; they exchange news only when they meet. No team of any size guarantees every robot at the exit by time T·d with T < 9 [Bampas2019Speeds, Chrobak2015GroupSearch], and the doubling strategy achieves 9. Proved in Lean over the survey's generated model, by a finite form of the argument of [Bampas2019Speeds].
---

# Row obligation_BaezaYates1995Parallel_line_f2f_0
role: support
label: Two robots: ratio 9
theorem: MobilityMatters/Survey/EvacuationLineNative/F2F.lean :: generatedClaims_BaezaYates1995Parallel_line_f2f_0
axioms: propext, Classical.choice, Quot.sound
checked: From the `#print axioms` lines of the file; the solver underneath (`nativeModelLineF2Fupper9`) was checked again on 13 November 2026 with `lake env lean`.

Some algorithm of the model is admitted on some instance, solves every instance it admits, and has real measure at most 9 on every instance (`RClaim` with `RBound.atMost 9`; robots, colours and memory unbounded). The measure is the ratio `T` the algorithm declares, and solving an instance means that every robot reaches the exit by `T · d`. Proved with two robots.

# Row obligation_Chrobak2015GroupSearch_line_f2f_1
role: support
label: Ratio 9 suffices
theorem: MobilityMatters/Survey/EvacuationLineNative/F2F.lean :: generatedClaims_Chrobak2015GroupSearch_line_f2f_1
axioms: propext, Classical.choice, Quot.sound
checked: From the `#print axioms` lines of the file; the solver underneath (`nativeModelLineF2Fupper9`) was checked again on 13 November 2026 with `lake env lean`.

The same proposition as the row above (the survey records the upper bound twice, from two sources). The library also proves the stronger form for every fixed team of `k ≥ 2` robots (`nativeModelLineF2Fupper9`).

# Row obligation_lb_Bampas2019Speeds_line_f2f_0
role: main
label: No ratio below 9, any team
theorem: MobilityMatters/Survey/EvacuationRows/LineF2FLower.lean :: lb_Bampas2019Speeds_line_f2f_0
depends: obligation_Chrobak2015GroupSearch_line_f2f_1 (nonvacuity)
axioms: propext, Classical.choice, Quot.sound
checked: The output was checked again on 13 November 2026 with `lake env lean` against the current build.

Every algorithm of the model that solves every instance it admits has, for every `ε > 0`, an instance on which its measure is at least `9 − ε` (`RNeeds 9`, the survey's reading of a lower bound on a ratio as a supremum). The proof gives more: every such algorithm declares a ratio of at least 9, so the bound is attained. The statement covers teams of every size, since an algorithm of the model may have any number of robots.

# Row obligation_lb_Chrobak2015GroupSearch_line_f2f_1
role: main
label: No ratio below 9 [Chrobak et al.]
theorem: MobilityMatters/Survey/EvacuationRows/LineF2FLower.lean :: lb_Chrobak2015GroupSearch_line_f2f_1
depends: obligation_lb_Bampas2019Speeds_line_f2f_0 (same)
axioms: propext, Classical.choice, Quot.sound
checked: The output was checked again on 13 November 2026 with `lake env lean` against the current build.

The same proposition as the row above, recorded by the survey from [Chrobak2015GroupSearch]; one Lean proof (`lower_nine`) serves both rows.

# Row obligation_optimal_time_line_f2f
role: main
label: The ratio is exactly 9
theorem: MobilityMatters/Survey/EvacuationRows/LineF2FLower.lean :: optimal_time_line_f2f
depends: obligation_Chrobak2015GroupSearch_line_f2f_1 (uses), obligation_lb_Bampas2019Speeds_line_f2f_0 (uses)
axioms: propext, Classical.choice, Quot.sound
checked: The output was checked again on 13 November 2026 with `lake env lean` against the current build.

Both halves: some algorithm solves every instance it admits and has measure exactly 9 on every instance (`RBound.exact 9`), and no algorithm that solves every admitted instance does better (`RNeeds 9`).

# Section model
The model is the search assembler (`Assemble/Search/Compose.lean`) on the variant's axes: the domain is a line (the first axis of the plane), there are no faults, all robots have speed 1, and communication is face to face. An instance is a team of `k ≥ 1` robots at the origin and one exit at the point `x` of the line with `|x| ≥ 1`. An algorithm gives every robot a trajectory for every instance, and declares a ratio `T`; it is admitted on the instances whose team is its own. It must be *admissible*: every robot starts at the origin, moves at speed at most 1 and stays on the line, and, face to face, a robot may move differently in two instances only after it has met a robot that had found the exit of one of them (`CommOk`). It *solves* an instance when every robot is at the exit at some time `t ≤ T · |x|`. The real measure of the model, `cost`, is the declared ratio `T`.

# Step 1 | What a solver gives on the line
lean: MobilityMatters/Techniques/LineSearch/FaceToFace.lean :: LineRuns
lean: MobilityMatters/Survey/EvacuationRows/LineF2FLower.lean :: runsOf [statement]

Take an algorithm of `k` robots that solves every instance it admits. For each exit `x` with `|x| ≥ 1` it gives a run: the trajectories of the `k` robots. These runs start at the origin, have speed at most 1, stay on the line, satisfy the face-to-face condition between any two of them, and in the run of `x` every robot is at `x` by time `T · |x|` (`LineRuns`, built from the algorithm by `runsOf`). The rest of the proof uses nothing else.

# Step 2 | News travels at speed 1: the cone lemma
lean: MobilityMatters/Techniques/Trajectories/LightCone.lean :: F2FCausal
lean: MobilityMatters/Techniques/Trajectories/LightCone.lean :: agree_or_cone [statement]
lean: MobilityMatters/Techniques/Trajectories/LightCone.lean :: agree_before [statement]

Compare the runs of two exits `va` and `vb`, first found at the times `Fa` and `Fb`. A robot can move differently in the two runs only once news of an exit has reached it, and news moves with the robots, at speed at most 1. So, up to any time `τ`, either a robot moves the same way in both runs, or it first diverges at a time `D ≤ τ` at a point that lies in the light cone of a discovery: within distance `D − Fa` of `va`, or within `D − Fb` of `vb` (`agree_or_cone`). In particular the two runs agree up to the first of the two discoveries (`agree_before`). The proof orders the robots by their first divergence and passes the cone from the robot that brought the news to the robot that received it. It needs only the weakest reading of “face to face” (the meeting and the discovery may be in either run), so it holds for the model's condition.

# Step 3 | The first discovery is a time
lean: MobilityMatters/Techniques/LineSearch/FaceToFace.lean :: first_hit [statement]

If some robot reaches a point `v`, there is a first time at which some robot is at `v`: the set of such times is closed, because the trajectories are continuous (`contOn`), and bounded below by 0.

# Step 4 | The step: [Bampas2019Speeds], Lemma 3.3, in a finite form
lean: MobilityMatters/Techniques/LineSearch/FaceToFace.lean :: LineRuns.step [statement]

Suppose that every exit is reached by all robots by `T · |x|`, and let `T < c`. Fix a far exit `X ≥ 1`; in its run nothing is found before time `X`, since no robot is farther from the origin than the time. Let robot `i` be at a point at distance `d` from the origin at a time `s < X` of this run, and let `m = (s + d)/(c − 1) ≥ 1`. Put an exit `y` on the other side of the origin from robot `i`, at distance `m`. Its deadline is `T · m < c · m = s + d + m`, and robot `i` is at distance `d + m` from `y` at time `s`.

* If robot `i` moves in the run of `y` as in the run of `X` up to time `s`, it cannot reach `y` after `s` in time, so it was at `y` at some time `t < s` in both runs; from `y` to its position at `s` it needs `d + m`, so `t ≤ s − d − m`.
* Otherwise it diverged at some `D ≤ s` inside the cone of the discovery of `y` (the cone of `X` is empty before `X`); since it moves at speed at most 1, the first discovery of `y` happened by `s − d − m`, and before both discoveries the two runs agree (step 2), so the robot that found `y` was at `y` at that time in the run of `X` too.

Either way, in the run of `X` some robot is at distance `m` from the origin at a time at most `s − d − m`.

# Step 5 | The quadratic inequality
lean: MobilityMatters/Techniques/LineSearch/FaceToFace.lean :: key_ineq [open]

Write `θ = d/s` for the ratio of distance to time of the robot of step 4. The robot it produces has ratio at least `m/(s − d − m) = (1 + θ)/(c − 2 − cθ)`. For `8 < c < 9`, `δ = (9 − c)/36` and `θ ≥ 0`, one has `(θ + δ)(c − 2 − cθ) ≤ 1 + θ` (`key_ineq`; multiplied by `4c` the difference is a square plus non-negative terms plus `(9 − c)(11c − c² − 9)/9 > 0`). So each step raises the ratio by at least `δ`.

# Step 6 | The iteration
lean: MobilityMatters/Techniques/LineSearch/FaceToFace.lean :: iterate_false [statement]

Start from any robot at the time `H = (c − 1)^(N+1)` in the run of `X = H + 1`, and apply step 4 `N` times. The time at least divides by `c − 1` at each step (a robot at distance `m` at time `h'` has `h' ≥ m ≥ h/(c − 1)`), so it stays at least `c − 1` and `m ≥ 1` throughout; and the ratio grows by `δ` each time. After `N > 1/δ` steps some robot would be farther from the origin than the time allows, which is impossible (`iterate_false`).

# Step 7 | No ratio below 9
lean: MobilityMatters/Techniques/LineSearch/FaceToFace.lean :: LineRuns.nine_le
lean: MobilityMatters/Survey/EvacuationRows/LineF2FLower.lean :: lower_nine

If an algorithm declared `T < 9`, take `c = (max(T, 8) + 9)/2`, so that `8 < c < 9` and `T < c`, and `N = ⌈36/(9 − c)⌉ + 1`: steps 4 to 6 give a contradiction (`nine_le`). So every solver declares `T ≥ 9`; its measure is `T` on every instance, which gives `RNeeds 9` in its attained form (`lower_nine`). This proves both lower-bound rows.

# Step 8 | The upper bound: the doubling strategy
lean: MobilityMatters/Survey/EvacuationLineNative/F2F.lean :: doublingPlanStrategy
lean: MobilityMatters/Techniques/LineSearch/Doubling.lean :: turnDist
lean: MobilityMatters/Survey/EvacuationLineNative/F2F.lean :: simultaneous_arrival [statement]
lean: MobilityMatters/Survey/EvacuationLineNative/F2F.lean :: nativeModelLineF2Fupper9 [statement]

All robots walk together along the doubling path: to distance 1 on one side and back, to distance 2 on the other side and back, to 4, to 8, and so on, turning at `2^i` on alternate sides. An exit at distance `d ≥ 1` is reached by time `9d` (`doublingPlan_reaches`), and since the robots move together they are all there at the same time (`simultaneous_arrival`). The robots never need to communicate, so the face-to-face condition holds trivially, and the strategy declares `T = 9`. This solves every instance of any fixed team `k ≥ 2` (`nativeModelLineF2Fupper9`), and gives the two upper-bound rows with two robots.

# Step 9 | The optimality row
lean: MobilityMatters/Survey/EvacuationRows/LineF2FLower.lean :: optimal_time_line_f2f [open]

The doubling strategy of two robots has measure exactly 9 on every instance (`solver_cost`) and solves every instance it admits; with step 7 this is the optimality row.

# Section routine
The cone lemma of step 2 is the longest part (`Cone.lean`, an induction over the robots ordered by their first divergence, with a limit at the divergence time, `step_bound`, `good_step`, `all_good`); the page shows its statement only. The rest is routine: points of the line as points of the plane (`dist_on_line`, `lp_zero`), the well-formedness of the line instances (`lineInst_wf`, `lineInst_shape`), and reading the model's admissibility and goal as the fields of `LineRuns` (`runsOf`).

# Section not-formalised
* **The source's bound is asymptotic, the formal one is not.** [Bampas2019Speeds] prove that the evacuation time is at least `9d − o(d)`: the ratio tends to 9 as the distance grows, even allowing an additive term. The model has one ratio `T` for all exits at distance `d ≥ 1`, with no additive term, and the proof (step 6) uses exits at every scale from `c − 1` to `H`. So the formal statement is: no algorithm meets the deadline `T · d` for every `d ≥ 1` with `T < 9`. The asymptotic form, which would exclude strategies with ratio below 9 plus an additive constant, is not formalised.
* The upper-bound rows are proved by the synchronized doubling strategy, not by the protocols of the sources (in [BaezaYates1995Parallel] the robots search at speed 1/3 and the finder fetches the other; in [Chrobak2015GroupSearch] the finder waits or the two robots search in opposite directions). Only the bound, ratio 9, is the sources'.

# Section caveats
* **What “evacuate” means in the model.** A robot evacuates when it is at the exit at some time up to the deadline; it need not stay there, and the robots need not arrive together. For the lower bound this makes the statement stronger (a weaker goal is already impossible below 9). For the upper bound it is weaker than the survey's evacuation; the doubling robots do arrive together (`simultaneous_arrival`) but are not shown to stop at the exit.
* **The measure is declared.** The model's measure is the ratio `T` the algorithm declares, and solving means meeting the deadline `T · d` on every instance; the least such `T` is the competitive ratio over exits at distance at least 1.
* **Distances below 1.** The model's exits are at distance at least 1 (the usual normalisation); the doubling strategy's first turn is at distance 1.

# Section differences
* [Chrobak2015GroupSearch]'s proof of its Theorem 3 treats only the algorithms whose explored segment does not grow at rate exactly 1/3; the survey records this, and [Bampas2019Speeds] call the argument partial and complete it (Corollary 3.4). The Lean proof follows [Bampas2019Speeds], so it covers every algorithm, and serves both lower-bound rows. The plan of the proof is in [the notes of 11 November 2026](../report-cheap-rows-2026-11-11.html), §7.1.
