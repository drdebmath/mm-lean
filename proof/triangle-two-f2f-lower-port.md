# W7: two face-to-face robots in the unit triangle

## Status and model

The generated row `evacuation.obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0` remains **STATED ONLY**. Its proposition is `RNeeds model_triangle_two_f2f (1 + 2 / Real.sqrt 3)`. No unconditional proof of that proposition has been added. The conditional bridge described below does not discharge its premise. The generated model has two deterministic unit-speed robots, one boundary exit, face-to-face communication, no faults and the goal that all robots evacuate. The lower-bound adversary can select centroid starts. Admission requires the instance team to match the algorithm's team; the real-valued measure is the expectation of the strategy's constant claimed deadline `T`.

## Literature and source

| Paper | Model and result | Relation |
|---|---|---|
| Chuangpishit et al. (2020), *Evacuating Equilateral Triangles and Squares in the Face-to-Face Model* | Two unit-speed robots start at the centroid of a unit equilateral triangle and communicate face to face; Theorem 3.2 states the lower bound `1 + 2/√3`. | Exact target. The proof uses the three vertices, three side midpoints, and further boundary points. |

The local `Chuangpishit2020Triangles.pdf`, Theorem 3.2 and Lemmas 3.1–3.6, was read with `pdftotext`. This is a port of a published result, not a novelty claim. No independent forward-citation survey was performed. The full paper was accessible locally.

## Method and verified results

The following are checked in `MobilityMatters/Survey/EvacuationRows/TriangleTwoLower.lean`. The first two and the two witnesses are from the preceding session; the discovery, infimum, geometric-margin and conditional-bridge lemmas were added in the third session:

* `meeting_distance`: for arbitrary unit-speed trajectories, if robot i visits p at a, meets robot j at m, and j visits q at b, with `0 ≤ a ≤ m ≤ b`, then `dist p q ≤ b - a`.
* `divergence_before_visit`: the existing information-cone lemma supplies a necessary propagation-time inequality for a robot whose paths in two causal runs differ before the robot visits p. The result uses the generated face-to-face causal condition, first-discovery lower bounds, unit speeds and a common start; no identical-behaviour assumption is added.
* `two_unvisited_lower`: given `VertexRuns` and two candidate exits a and b whose **own-run** first-discovery times are both at least τ, `τ + dist (V.v a) (V.v b) ≤ V.T`. The proof uses agreement through the earlier first discovery and a subsequent speed bound. This is a precise two-run version of the paper's Observation 3.1, rather than an assumption that the two robots behave identically. Translating unvisited points in a selected run into these own-run first-discovery hypotheses is still required in applications.
* `three_visits_time`: an arbitrary unit-speed robot visiting three separated points must spend the initial distance plus the two intervening distances. This is one ingredient of the fifth-discovery argument, not the complete pigeonhole or ordering argument.
* `earlier_discovery_on_last_run` and `finite_last_discovery`: in a last-discovery run chosen from any nonempty finite family, every candidate exit is first visited at its own-run first-discovery time. The statements allow ties.
* `strict_margin_near_infimum` and `strict_margin_approximate_minimiser`: for a nonempty bounded-below set, a strict continuous margin at its infimum holds at an actual member, and that member can be chosen within any prescribed positive distance of the infimum. These are the real-analysis part of the requested limiting argument; no theorem yet identifies the relevant unvisited set, proves its nonemptiness, or derives the required path-length estimates.
* `lemma32_distance_margin`: the strict geometric inequality used in Lemma 3.2 holds on the entire line through the paper's A and B, and thus on BD, using `Real.sqrt 3` exactly. Its proof bounds the distances from the centroid and F to the line and uses the triangle inequality. This verifies one distance comparison, not the complete lemma.
* `triangle_boundary_runs`: for any indexed family of valid triangle-boundary exits with a common positive lower bound on distance from the centroid, an arbitrary solver in the generated two-robot model produces the corresponding `VertexRuns`. The result preserves its claimed deadline, unit speeds, centroid starts, causality and evacuation of each robot. Its result now also records the start point explicitly.
* `triangle_two_row_of_boundary_lower`: the exact generated `RNeeds` row follows if the `VertexRuns` lower bound `1 + 2 / Real.sqrt 3` is proved for the family of **all** boundary exits, two robots, and the centroid start. The theorem constructs a common positive boundary distance from the centroid's interior membership. Its premise is unproved, so this is a conditional bridge, not a proof of the row. The premise is stated for the abstract `VertexRuns` conditions, which do not explicitly restrict trajectories to remain inside the triangle; if that stronger premise proves inappropriate, refine the run structure and establish the domain condition from the generated model before using the bridge.
* `triangle_two_tour`: the existing perimeter tour is a solver for all its admitted worlds in the very same generated model.
* `triangle_two_smaller_cost`: the idle strategy and a centroid/vertex-exit world give an admitted pair of cost zero in that same model. This strategy is not asserted to solve evacuation; zero is strictly below the positive target bound.

The key meeting and information-cone inequalities need no causality or continuity assumptions beyond those enforced by the assembler: speed bounds provide continuity on nonnegative time, and the generated `CommOk` supplies face-to-face causality. No model gate of the requested kind has been established.

## Computer checks and non-vacuity

Third-session final targeted command: `LEAN_NUM_THREADS=1 lake build MobilityMatters.Survey.EvacuationRows.TriangleTwoLower` exited 0. `LEAN_NUM_THREADS=1 lake env lean /tmp/w7_third_axioms.lean` exited 0 and audited every new theorem and the changed `triangle_boundary_runs`: each depends only on `propext`, `Classical.choice`, and `Quot.sound`. An intermediate build exited 1 because the conditional bridge initially used an incorrect namespace for `Claims`; the namespace was corrected and the final targeted build passed. The sole direct module import is `MobilityMatters.Survey.EvacuationRows.FaceToFaceLower`. No full library build was run, per house rules. The same-model solver and smaller-cost witness from the preceding session remain in the module.

## Caveats

The source's proof still requires careful reconstruction. In Lemma 3.2 it describes the closest point to B on BD that robot R2 has not visited before reaching F. An unvisited subset need not have a closest point: the visited trace through a finite time is closed by continuity, so its complement on the segment can be relatively open. The new approximate-minimiser theorem provides the epsilon step for any identified nonempty bounded-below unvisited set with a strict continuous margin, but the geometric and trajectory premises still have to be connected to that set; the sentence cannot simply be formalised as stated. This observation does not by itself refute the paper's theorem.

The proof of Lemma 3.3 contains a further false **local geometric assertion**. It says that, if a point p on BC is unvisited at `t_D`, neither A nor p can be visited before `t_D + √3/4`. The following exact unit-speed prefix satisfies the stated local visit order, the bounds on `t_E`, and even has a meeting after both `t_C` and `t_D` but before `t_E`, yet visits p sooner:

* Use the paper's coordinates `B=(0,0)`, `C=(1,0)`, `A=(1/2,√3/2)`, `O=(1/2,√3/6)`, `D=(1/4,√3/4)`, `E=(3/4,√3/4)`, `F=(1/2,0)`. Let `G=(3/4,1/10)` and `p=(9/10,0)`.
* R1 follows `O → F → G → C` at unit speed, then waits at C until `t_D`; it then goes `C → p → E`. R2 follows `O → B → D` at unit speed, so `t_D = √3/3 + 1/2`. R1 has reached C by then. At `t_D`, p is unvisited and A is unvisited; R1 reaches p at `t_D + 1/10 < t_D + √3/4`.
* The first visits of the six marked points occur in order F, B, C, D, E, A. R1 reaches E at `t_E = √3/3 + 3/5 + √21/10`, which lies in `[1 + √3/6, 1/2 + 2√3/3)`. All segments are inside the triangle.
* For a meeting before E, let `M = p + (19/20)(E-p)`. After reaching D, R2 travels to M and waits there; R1 reaches M strictly before E. R2 can arrive by then because `|DM| ≤ |DE| + |EM| = 1/2 + √21/200 < 1/10 + 19√21/200`, the elapsed time from `t_D` to R1's arrival at M. R2's path from D to M does not visit p or E first.

This prefix refutes the quoted local delay claim under these trajectory and timing conditions. It is **not** a counterexample to Lemma 3.3: no globally successful algorithm with worst-case evacuation time below the target is supplied, and the paper also reasons under that global contradiction hypothesis. A repair would have to derive the required coverage from that global hypothesis or use a different argument; the claim cannot be imported as an unconditional geometric lemma. The source also states several geometric verifications without full calculations and gives Lemma 3.6 by analogy. These details, the tie cases for simultaneous first discoveries, and the transfer from a selected run to the counterfactual exit runs remain to be checked. The abstract two-unvisited lemma alone does not establish the source's boundary-point construction.

## What remains open for this port

The immediate unresolved step is Lemma 3.2: construct a nonempty set of points on BD unvisited by R2 before F, justify how the trace at its infimum gives the paper's `O–P–B–F` path-length bound regardless of whether the limiting point was reached before or after B, and exclude a timely R1 visit in all relevant orderings. Apply the approximate-minimiser result with the strict distance margin; also prove the comparison with the counterfactual runs rather than assuming it. The general infimum theorem alone does not prove those facts. Then repair the local inference in Lemma 3.3 described above and formalise Lemmas 3.3–3.6, the fifth-discovery pigeonhole and all cases of Theorem 3.2, and discharge the precise premise of `triangle_two_row_of_boundary_lower`. Audit subsequent theorems and rerun the targeted build.

No configuration falsifying a lemma as stated was established, so the requested false-lemma stop condition was not invoked. Nor has a missing assembler causality or continuity condition been established. This is an incomplete proof port: the unproved boundary-case analysis, not the conditional bridge or non-vacuity witnesses, is the remaining mathematical obstacle.

## Lemma 3.3 port (10 November 2026)

**Result.** All sixteen lemmas of §5.2 of `proof/triangle-lemma33-repair.md` are proved in Lean, with no `sorry`, `admit`, new `axiom` or `native_decide`. The repaired Lemma 3.3,

```
theorem lemma33_lower (V : VertexRuns Boundary33 2) (H : Case33 V) : L33 ≤ V.T
```

is proved with exactly the §5.2 interface: its only hypothesis is `Case33 V` (the §5.1 structure), and it has no premise saying that `BC` is covered at `t_D`. `L33 = 1 + 2/√3` is `lemma33_exact_constant`. The generated row `evacuation.obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0` stays **STATED ONLY**: Lemma 3.3 is one branch of Case 3 of Theorem 3.2, and Lemmas 3.2, 3.4–3.6, the fifth-discovery argument and the reduction to these branches are still unproved (§5.3 of the repair report).

**Where the work is.** The §5.1 declarations and lemmas 2, 3, 4, 6, 7, 8, 10, 11, 12, 13 were already proved in `MobilityMatters/Survey/EvacuationRows/TriangleTwoLower.lean`, in namespace `MobilityMatters.Survey.EvacuationRows.TriangleTwoLower` (commit `dab7e5ea`, 6 November, "partial work on the repaired Lemma 3.3 chain"; the earlier sections of this report do not mention them). Declaring them again in the same namespace would clash, so the new file imports them, and that file was not edited. The new file `MobilityMatters/Survey/EvacuationRows/TriangleLemma33.lean` (456 lines) imports `TriangleTwoLower`, uses the same namespace and opens, and adds lemma 1 (bundled), lemmas 5, 9, 14, 15, 16, and the coordinate helpers they need. Its module docstring has the same table as below.

| § 5.2 | Lean name | file | status |
|---|---|---|---|
| 1 | `lemma33_geometry` (bundle) and its parts: `lemma33_exact_constant`, `lemma33_positive_margin`, `lemma33_radius_bounds`, `lemma33_base_side_projection`, `lemma33_base_side_height`, `lemma33_line_side_distance`, `lemma33_line_height`, `lemma33_centroid_side_lower`, `lemma33_base_D_height`, `lemma33_marked_distances`, `base33_frontier`, `side33_frontier`, `ce33_frontier` (TriangleTwoLower); `dist_C_side33`, `dist_side_E33`, `dist_CE_F33`, `dist_CE_D33`, `dist_C_E33`, the witness `ce33_third`, `dist_O_P33`, `dist_C_P33`, `dist_A_P33` (new) | both | proved |
| 2 | `unvisited_reference_to_own`, `two_unvisited_on_reference` | TriangleTwoLower | proved, signature as in §5.2 |
| 3 | `agree_through_visit_of_cone_gaps` | TriangleTwoLower | proved, as in §5.2 |
| 4 | `lemma33_B_before_D` | TriangleTwoLower | proved, as in §5.2 |
| 5 | `lemma33_C_before_F_impossible` | new | proved, as in §5.2 |
| 6 | `lemma33_base_covered_before_tau` | TriangleTwoLower | proved, as in §5.2 |
| 7 | `lemma33_C_run_at_D`, `lemma33_D_before_tau`, `lemma33_ordered_visit_times` (the two recorded bounds) | TriangleTwoLower | proved, weaker hypotheses (see below) |
| 8 | `lemma33_shared_base_point`, `lemma33_shared_base_time` (`radius33 x + 1 - x ≤ t_C`) | TriangleTwoLower | proved, weaker hypotheses |
| 9 | `lemma33_R1_avoids_AB_through_E` (and the stronger `lemma33_R1_avoids_line_through_E`) | new | proved, fewer hypotheses |
| 10 | `lemma33_useful_C_divergence` | TriangleTwoLower | proved, weaker hypotheses |
| 11 | `lemma33_max_AB_before` | TriangleTwoLower | proved, explicit inputs (see below) |
| 12 | `lemma33_path_charge`, `lemma33_combined_charge` | TriangleTwoLower | proved; `path_charge` exactly as in §5.2 |
| 13 | `lemma33_detour_arithmetic` | TriangleTwoLower | proved, as in §5.2 |
| 14 | `lemma33_two_unvisited_witness` | new | proved, conclusion as in §5.2, explicit inputs |
| 15 | `lemma33_F_before_C_impossible` | new | proved, as in §5.2 |
| 16 | `lemma33_lower` | new | proved, as in §5.2 |

**Signature changes, and why.** None of them adds a hypothesis. Each one drops a hypothesis or weakens it, or spells out what §5.2 described in words.
* Lemmas 7, 8, 10 (existing) take the orders as `V.F b33 ≤ V.F d33` and `V.F f33 ≤ V.F c33` instead of strict ones, and `lemma33_C_run_at_D` has no `hT`. These are weaker hypotheses, so the lemmas are stronger; lemma 15 passes `hBD.le`, `hFC.le`.
* Lemma 9 has no `hT` and no `hFC`: the proof uses only `t_C ≥ |OC| = 2y`, not the order of `F` and `C`. `lemma33_R1_avoids_line_through_E` proves it for every point `side33 u` of the line `AB`, not only `u ∈ [0,1]`. The §5.2 form is derived from it.
* Lemma 11 (existing) takes `hdm : V.F d33 ≤ m`, `hm : V.run a33 1 m = M` and `htail : m + dist M l33C ≤ V.T`, which is the part of "a useful `m, M`" that it uses.
* Lemma 12's `lemma33_combined_charge` (existing) takes the visits of lemmas 8 and 11 as explicit hypotheses. §5.2 gives only its conclusion.
* Lemma 14 takes `hm`, `hnews : V.F c33 + dist l33C M ≤ m`, `htail`, the maximum-progress data `hu`, `hu1`, `hmax`, and `hcharge`, which spell out "useful `m, M`, maximum progress `u`, and the combined charge". It has no `hFC`, which it does not use. The agreement of the two runs through `m` and the strict `t_D < m` from lemma 10 are not needed in lemma 14. They enter only through lemmas 11 and 12. The conclusion is verbatim from §5.2, with `ε = min((1-u)/2, (L-T)/2, (1/2-3y/2)/2)` and `s = 4y + u + ε`.
* Lemma 1 is one conjunction, `lemma33_geometry`, of the named parts.

**No stop rule invoked.** No lemma of §5.2 was false as stated, and every step of §§4.1–4.6 went through as written. One range is worth stating precisely. §3.2's "every point on `CE` is at distance at least `1/2` from `D`" holds on the segment `CE` (`ce33 z`, `z ∈ [0,1/2]`), which is how it is used (`P = ce33 (1/3)`). It fails beyond `E`: `ce33 (3/4)` is at `√3/4 < 1/2` from `D`. `dist_CE_D33` is stated with `z ∈ [0,1/2]`. The witness proof of lemma 5 uses the sharper `dist (ce33 (1/3)) l33D ≥ 7/12`, `≥ h` to `B` and `≥ h/2` to `F` (`dist_P_D33`, `dist_P_B33`, `dist_P_F33`). In the case "`R1` visits `P` between `C` and `F`", the report's bound `|PF| ≥ h/2` is true but is not a height bound: the height of `P` is `y < h/2`. It holds because `|PF|² = 7/36 ≥ 3/16`.

**Checks.**
* `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.EvacuationRows.TriangleLemma33`: **exit 0** ("Build completed successfully", 9046 jobs). The only warnings are the existing unused-simp-argument warnings of `TriangleTwoLower.lean`. The new file compiles with no warnings (`lake env lean` on it prints nothing).
* Axiom audit: `(temporary folder)`, run with `LEAN_NUM_THREADS=2 lake env lean` (exit 0). It runs `#print axioms` on 50 declarations: every new theorem, and every §5.2 lemma in `TriangleTwoLower.lean`. Each depends on exactly `[propext, Classical.choice, Quot.sound]`. The file also has `#check @lemma33_lower`, which prints `∀ (V : VertexRuns Boundary33 2), Case33 V → L33 ≤ V.T`.
* `grep` finds no `sorry`, `admit`, `native_decide` or `axiom` in the new file.
* No full `lake build` was run, per house rules. (Another session's full build was running at the same time; the targeted build did not conflict with it.)

**Caveats.**
* `TriangleLemma33.lean` is not imported by `MobilityMatters.lean`, because the task said not to touch it. A build of the default target therefore does not compile it, and it must be built by name as above. Adding the import is a one-line change for the main session.
* `lemma33_lower` is a branch lemma. Its hypotheses `Case33 V` encode the branch of Theorem 3.2 (last discovery `A`, `R1` at `C, F, E`, `R2` at `B, D`, `1 + y ≤ t_E < 1/2 + 4y`). Whether some algorithm reaches this branch is not shown here, and it does not need to be: Theorem 3.2 will invoke the lemma only on runs that satisfy it.
* The lemmas of `TriangleTwoLower.lean` were written in the earlier session. This session checked them by the build, by the axiom audit, and by comparing their statements with §5.2 (differences listed above).
* The "What remains open" paragraph above, written before the repair, still lists "repair the local inference in Lemma 3.3". That item is now done in Lean. Still open: Lemma 3.2 and Lemmas 3.4–3.6 (`lemma32_lower`, `lemma34_lower`, `lemma35_lower`, `lemma36_lower` of §5.3), the fifth-discovery pigeonhole, Cases 1 and 2 of Theorem 3.2, the relabellings, and the premise of `triangle_two_row_of_boundary_lower`.

## Theorem 3.2 port (10 November 2026)

*Written during the port; the final status is at the end of this section.*

**Build situation during the port.** At 13:22 the fix lane's new `Assemble/Search.lean` (the
repaired `CommOk`) was compiled, and `Survey/EvacuationRows/Polygons.lean` did not build against
it at that moment, so no module downstream of `Polygons` could be built. To keep a compiler in
the loop, the new files were first checked against a stand-alone stub
(`…/scratchpad/stub/Stub33.lean`, Mathlib only, outside the repository): verbatim copies of the
definitions they use (`SpeedBounded`, `FaceToFace`, `F2FCausal`, `VertexRuns`, the points and
`Hit33`, `MidpointVertex33`, `Case33`) and the statements of the upstream lemmas with `sorry`.
The stub is a development aid only; every file is then built for real (below).

**Interface change absorbed.** The fix lane changed `F2FCausal` (`Cone.lean`) to its weakest
reading: the meeting may be in either run (`FaceToFace γa j i u s ∨ FaceToFace γb j i u s`).
`VertexRuns` is unchanged. The causal field of `transport33` was adapted with the helper
`faceToFace_transport` (a meeting in either run is transported to a meeting in the same run).
Nothing else in the design depends on the form of `F2FCausal`: P4 uses
`agree_through_visit_of_cone_gaps`, whose statement did not change.

### Inventory against §5 of the design (taken over from the interrupted agent; statuses updated at the end)

The previous agent was interrupted before writing its report. On taking over, the three untracked
files were built (`LEAN_NUM_THREADS=3 lake build MobilityMatters.Survey.EvacuationRows.TriangleTools
…TriangleSymmetry …TriangleLemma32`): `TriangleTools` and `TriangleSymmetry` built (exit 0);
`TriangleLemma32` failed at lines 170 and 182 ("No goals to be solved"). Cause: in
`hop_ge33 … (by rw [dist_comm]; exact dPC)` the bound `d` is an implicit argument, so `rw`
closed the goal by `rfl`, instantiating `d := dist l33C P`. Fixed by passing
`dPC.trans_eq (dist_comm _ _)` (and the same for `dPF`); the file then built (exit 0).

| §5 | design name | Lean name (file) | status |
|---|---|---|---|
| 5.1 | `VertexRuns.F_eq_of_spec` | `F_eq_of_spec33` (Tools) | proved |
| 5.1 | `visit_then_far_exit` (P4) | `visit_then_far_exit` (Tools) | proved |
| 5.1 | `start33` | `from_centroid33` (Tools); additive forms `start_ge33`, `hop_ge33` (Lemma32) | proved |
| 5.1 | `A_unvisited_before` (P6), `forced_visit33` (P3) | same (Tools) | proved |
| 5.1 | `y33_tight` | same (Tools) | proved |
| 5.2 | `m33`, `marked_centroid`, `marked_sep`, `m33_injective`, `opp_far_A/B/C` | same, plus `m33_vals`, `marked_sep_list` and the distances `dist_O_A33 … dist_B_F33`, `half_le_h33`, `y33_pos` (Tools) | proved |
| 5.3 | `triangleExit_iff`, `mirBC33`, `mirAC33` and their lemmas, `mirBCb`, `mirACb`, the twelve images | same, plus `pt_ext33`, `mirBCb_invol`, `mirACb_invol` (Symmetry) | proved |
| 5.3 | `transport33`, `_T/_v/_c/_run`, `transport33_F`, `transport33_hit` | same, plus `faceToFace_transport` (Symmetry) | proved |
| 5.3 | `V.mirBC`, `V.mirAC`, `V.mirBCswap`, `V.swap33` | `mirBCV`, `mirACV`, `mirBCswapV`, `swapV` (Symmetry); the swap is `swap2 = ![1, 0]` | defined |
| 5.4 | `Flag33`, `Flag33.transport` | same, plus `MidpointVertex33.flag`, `.of_flag` (Symmetry) | proved |
| 5.5 | geometry of `p33`, `q33` | `side33_third`, `dist_O_p33`, `dist_p33_B`, `dist_p33_D`, `dist_A_p33`, `dist_F_side33`, `dist_q33_E`, `dist_p33_q33`, `p33`, `q33` (Lemma32) | proved |
| 5.5 | `lemma32_lower` | same (Lemma32) | proved (after the fix above) |
| 5.5 | `lemma34_core`, `lemma34_lower`, `lemma36_lower` | same (Lemma34) | proved |
| 5.5 | geometry of `w35`, `r35`, `s35`; `lemma35_lower` | `d35_*`, `w35`, `r35`, `s35`, `lemma35_lower` (Lemma35) | proved |
| 5.5 | `case3_R1`, `case3_std` and helpers | same, plus `case3_EC/DA/DB/FC/FB` (Cases) | proved |
| 5.6 | `late_among_three` … `theorem32_lower`, `triangle_boundary_lower`, row term | same, plus `dispatch33` (Theorem32) | proved |

Deviation: the robot exchange is `swap2 := ![1, 0]` with `swap2_invol` (by `fin_cases`), instead
of `Equiv.swap 0 1`; only the involution property is used.

### Progress

* `TriangleLemma32.lean` (§4.7): `lemma32_lower`, after the fix of the implicit `d` above.
  `LEAN_NUM_THREADS=3 lake build MobilityMatters.Survey.EvacuationRows.TriangleLemma32`: exit 0.
* `TriangleLemma34.lean` (§4.8, §4.9): `hop_ge33'`, `hop_eq33`, `hop_eq33'`, `start_eq33`
  (orientation helpers), `lemma34_core` (Lemma 3.4′, exactly the design's statement),
  `lemma34_lower`, `lemma36_lower` (Steps 1–3, then `lemma34_core (mirBCswapV V hex hc)` with
  the four hits by `transport33_hit … mirBCb_a` and the four inequalities by `transport33_F`).
  Every row of the tables of §4.8 and §4.9 went through as written, with `y33_bounds`.
  `lake build …TriangleLemma34`: exit 0.
* `TriangleLemma35.lean` (§4.10): `base33_eq'`, the eighteen distances `d35_OW … d35_SR` of the
  table of §4.10 (each by `le_dist_pt33` or `dist_pt_eq33` and `nlinarith [sqrt3_sq]`), the
  witnesses `w35`, `r35`, `s35`, and `lemma35_lower`, in one proof with the six steps of the
  design as `have`s (`hBD`, `hC4`/`hF1`, `hdelay`, the visit of `R` by `R2`, the visit of `S`
  by `R2`, and the eight rows of Step 6). All constants as in the design (`23/100`, `3/40`,
  `3/100`, `λ = 9/200`), with `y33_tight`; every row, including the tight ones (margins
  `0.587 − 2y` and `0.879 − 3y`), closed by `linarith`. The step "`A` is not visited during
  `[0, σ_R]`" is proved inline (`hAR`) as in the design (the visit to `A` comes after `t_E`
  for `R1` and after `t_C`, `t_F` for `R2`); `A_unvisited_before` is not enough there, since
  `σ_R` can exceed `t_A`. `lake build …TriangleLemma35`: exit 0.
* `TriangleCases.lean` (§4.5, §4.6): `chain2_33`, `chain3_33`, `three_same_finder_time`,
  `same_finder_BC`, `R1_CD_impossible`, `R1_BDF_impossible`, `finder_on_A`, `case3_R1` (the
  sixteen assignments by `fin_cases` on the four finders, each closed by one of eight lemmas),
  `case3_std` (finder of `E` is `R1`, or `R2` and then `swapV`), and the five reflected pairs
  `case3_EC`, `case3_DA`, `case3_DB`, `case3_FC`, `case3_FB`, exactly by the table of §4.5.
  Deviation: `three_same_finder_time` concludes the disjunction
  `1 + y ≤ t_p ∨ 1 + y ≤ t_q ∨ 1 + y ≤ t_r` instead of `1 + y ≤ max …` (easier to use; it is
  the same statement). `lake build …TriangleCases`: exit 0.
* `TriangleTheorem32.lean` (§4.2–§4.4, §4.11, §5.6): `late_among_three` (Lemma A),
  `late_vertex_lower` (Lemma V, the design's statement), `dist_pos_of_ne33`,
  `late_vertex_A/B/C`, `fifth_bounds` (Lemma B, with the pigeonhole
  `Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to` and `Finset.two_lt_card`, as
  proposed), `midpoint_last_lower` (Case 2), `case3a_lower` (Case 3a), the thirty
  distinctness lemmas `ne33_xy`, `m33_cases`, `dispatch33`, `theorem32_lower`,
  `triangle_boundary_lower`, `Chuangpishit2020Triangles_triangle_two_f2f_lower`.
  `lake build …TriangleTheorem32`: exit 0.

### Deviations from §5 of the design

* `late_vertex_A/B/C` and `midpoint_last_lower` take the inequalities "found no later than
  the last discovery `pa`" one by one instead of `Last33 V a`; `Last33` is not defined.
* The top level does not case-split on `Fin 6` indices. `theorem32_lower` chooses `ia`, `ie`
  by `Finset.exists_max_image` as proposed, then passes `pa := m33 ia`, `pe := m33 ie` with
  `m33_cases` to `dispatch33`, which substitutes `pa` and `pe` (`rcases … with rfl | …`) and
  closes the 36 cases (6 excluded by `pe ≠ pa`, 15 Case 1, 6 Case 2, 3 Case 3a, 6 Case 3b).
* `three_same_finder_time` concludes a disjunction instead of a bound on the `max`.
* `swap2 = ![1, 0]` instead of `Equiv.swap 0 1`.
* No statement of the design was weakened, and no hypothesis was added. Every inequality of
  §4 went through with the design's constants. The two places the interrupted agent's code
  failed were Lean mistakes (an implicit bound instantiated by `rw`), not mathematical ones.
  The one extra argument the design leaves implicit is "`A` is not visited during
  `[0, σ_R]`" in Lemma 3.5. `A_unvisited_before` does not apply there, so it is proved inline
  from the positions of the robots at `t_E`, `t_C`, `t_F`, as the design's text says.

### Build commands and exit status (10 November 2026)

```
LEAN_NUM_THREADS=3 lake build MobilityMatters.Survey.EvacuationRows.TriangleTools \
  MobilityMatters.Survey.EvacuationRows.TriangleSymmetry \
  MobilityMatters.Survey.EvacuationRows.TriangleLemma32 \
  MobilityMatters.Survey.EvacuationRows.TriangleLemma34 \
  MobilityMatters.Survey.EvacuationRows.TriangleLemma35 \
  MobilityMatters.Survey.EvacuationRows.TriangleCases \
  MobilityMatters.Survey.EvacuationRows.TriangleTheorem32
# exit 0, "Build completed successfully (9053 jobs)"; only linter warnings
```

`grep` for `sorry`, `admit`, `native_decide` and `axiom` in the seven files: no match.
Size: 1943 lines in total (Tools 223, Symmetry 385, Lemma32 188, Lemma34 231, Lemma35 283,
Cases 233, Theorem32 400).

### Axiom audit

A scratch file outside the repository, importing `…TriangleTheorem32`, run with `lake env lean`
(exit 0):

```
#print axioms triangle_boundary_lower                              -- [propext, Classical.choice, Quot.sound]
#print axioms Chuangpishit2020Triangles_triangle_two_f2f_lower    -- [propext, Classical.choice, Quot.sound]
#print axioms theorem32_lower / lemma35_lower / lemma36_lower      -- the same
```

`#check @triangle_boundary_lower` gives exactly the premise of
`triangle_two_row_of_boundary_lower`, and `Chuangpishit2020Triangles_triangle_two_f2f_lower`
has the type
`Claims.evacuation.obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0 model_triangle_two_f2f model_triangle_two_f2f_assumptions`.

### Status

**Theorem 3.2 is proved in Lean** (`triangle_boundary_lower`), with the exact bound
`1 + 2/√3`, and so is **the row term** (`Chuangpishit2020Triangles_triangle_two_f2f_lower`). The
non-vacuity witnesses `triangle_two_tour` and `triangle_two_smaller_cost` already exist in
`TriangleTwoLower.lean`. Lean has now checked the design `proof/triangle-theorem32-design.md`
in full, including the margins of Lemma 3.5 and the unified "vertex found late" lemma, which
its author named as the main risks.

**Left for the main session** (outside this agent's brief): the seven new files are untracked
and are not imported by `MobilityMatters.lean`. The generated row's tracker entry still has to
be switched to the new term. Neither of those files was touched here.
