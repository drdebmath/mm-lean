# Leader election in programmable matter (`leader-election-amoebots`): the obligations of the family

Family: "Leader election in programmable matter"
(`../MobilityMatters/data/problems/leader-election-amoebots.json`), model
`programmable-matter`.  Twelve variants: `deterministic-chirality` (the standard one),
`randomized-chirality`, `deterministic-none`, `silbot`, `silbot-holes`,
`chirality-no-holes`, `stationary-chirality`, `stationary-direction`, `asynchronous`,
`oblivious-direction`, `sequential-stationary` and `self-stabilising`.  The two
measures of the family are **time** (asynchronous rounds) and **moves** (the total
number of expansions and contractions).

**The goals and the measures are formalised**, once, in
`MobilityMatters/Survey/LeaderElectionAmoebots/Goal.lean`:

* the goal of the family, which is the spec predicate of the family,
  `MobilityMatters.Specs.ElectsParticleLeader` (the one tagged
  `-- problem: leader-election-amoebots`), reused and not restated: `Goal` (the family
  goal), and one name per variant, `GoalDeterministicChirality`,
  `GoalRandomizedChirality`, `GoalDeterministicNone`, `GoalSilbot`, `GoalSilbotHoles`,
  `GoalChiralityNoHoles`, `GoalStationaryChirality`, `GoalStationaryDirection`,
  `GoalAsynchronous`, `GoalObliviousDirection`, `GoalSequentialStationary` and
  `GoalSelfStabilising` (`goal_iff_spec` says that the family goal *is* the spec
  predicate; `Variant.goal` collects the twelve goals);
* the readings of the goal: `GoalForever` (the election holds for ever, with the same
  leader -- `goal_iff_goalForever` proves that it is the same statement),
  `GoalAtMost k` (at most `k` leaders -- `goal_imp_goalAtMost`), and `GoalSilbotLeaders`
  (the SILBOT reading: one, two or three mutually adjacent contracted leaders, every
  other particle expanded, the configuration connected throughout --
  `goalSilbot_imp_goalAtMost`); the readings are **distinct**
  (`not_goalAtMost_imp_goal`, `not_goalSilbotLeaders_of_oneLeader`); and the reading on
  an execution of the Look--Compute--Move
  engine of `MobilityMatters/Common/Round.lean`, `amoebaRun` and `ExecutionGoal`
  (`executionGoal_of_flag`);
* the measures: the **time**, `ElectionTime` (the first round from which the election
  holds with a fixed leader; `electionTime_spec`, `electionTime_min`,
  `electionTime_le_iff`), and the **moves**, `MovesIn` and `MovesTotal` (a particle
  that changes its shape performs one move; `movesTotal_eq_zero_of_stationary` shows
  that a **stationary** run performs none, which is the sense in which the survey
  records the measure `moves` as *tight* with the value "no moves" for the stationary
  variants); the parameter `D`, the diameter of the configuration, is `diameter`
  (`le_diameter`);
* the **defaults** of the family: the standard values of the axes it records
  (`standardAssumptions`, checked against the ones the survey records for the standard
  variant by `standardAssumptions_agrees` and `standardAssumptions_eq`), the values of
  the axes a variant does not record (`defaults`), and the values of the axes the
  family **ignores** (`ignoredAxes` -- the survey records none, so the list is empty);
  the assumptions of the twelve variants are read off the generated file
  (`Variant.assumptions`, checked by `variantAssumptions_agree`);
* the **sanity** lemmas: the goal is met on the trivial instance -- a single particle,
  contracted at one node, which is the leader from the first round on
  (`trivial_electsLeader`, `trivial_goalAtMost` and the twelve variant lemmas) -- and it
  is **not** true of every run: a run in which every particle claims the leadership
  fails (`not_goal_allLeader`), a run in which nobody claims it fails
  (`not_goal_noLeader`), the readings that allow several leaders fail when there are
  too many of them (`not_goalSilbot_fourLeaders`,
  `not_goalStationaryChirality_sevenLeaders`), and the general symmetry obstruction is
  `not_goal_of_agreeing` (if all the particles believe the same thing, they all claim
  the leadership at once), and also for the reading "at most `k` leaders"
  (`not_goalAtMost_of_agreeing`).

**The models of the variants exist; the obligations are not stated over them yet.**
Every obligation of the survey is a statement over a `Formalization.Model` of one
variant (`MobilityMatters/Formalization/Framework.lean`).  The models of the twelve
variants have been assembled -- `model_<variant> : Formalization.Model`, in
`MobilityMatters/Survey/LeaderElectionAmoebots/Models.lean`, built by the generator
`scripts/generate_models.py` on the assembler of programmable matter
`MobilityMatters/Assemble/Matter.lean` from the components of the variant's axis
values (the table in the docstring of `Goal.lean` says which ones), with the check
`model_<variant>_assumptions` that the assumptions of the model are the ones the
survey records for that variant.  What is missing is the *statement* of each
obligation over its model and its proof: no obligation of the family is discharged, and
none is refuted.

* **STATED ONLY** -- the obligation is stated in `Claims.leader_election_amoebots` over the
  survey's interface (`Formalization.Model`), and the **model of its variant exists**
  (`model_<variant>` in `MobilityMatters/Survey/LeaderElectionAmoebots/Models.lean`,
  checked by `model_<variant>_assumptions`), but the obligation is not yet instantiated
  over that model and nothing is proved about it: the next step is to state it in
  `MobilityMatters/Survey/LeaderElectionAmoebots/Proofs.lean`, as `stmt_…`, and then to
  prove it.
* **PENDING model** -- the model of the variant does not exist.  **No row of this family
  carries this status**: the twelve models exist.

**Status (5 Nov 2026)**: rows 1–4 are PROVED (TEAM 2) and row 10a is PROVED, in
`MobilityMatters/Survey/LeaderElectionAmoebots/Proofs.lean` (see *Status on 5 November 2026*
below for what each proof is and is not). Every other row is STATED ONLY, and the section
says why the generated model cannot state it faithfully yet.

**Generator switch (6 Nov 2026): the team comes from the instance.** The models are now
`Assemble.MatterTeam.assembleT` (one rule for every positive number of particles, the number
of particles supplied by the instance; `model_<variant>_teamAt`), and the generated
obligations are `ClaimT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`,
`leader_election_amoebots_team_shape`). No source of the family restricts the number of
particles, so every row's team class is every admitted team (`Bound.finite`); the scoped
impossibility of [Bazzi2019Stationary] (row 10a) keeps the exact team two of the source.
Every booked row keeps its status: rows 1–4 are rebound to the exact-two sub-family of the
generated models (`TeamShapes.proof_…_team2`, `ClaimT model (Bound.exact 2) …`; still
PROVED (TEAM 2), the uniform rows are unproved), and row 10a is the generated row itself
(`TeamShapes.proof_lb_Bazzi2019Stationary_stationary_chirality_0`, PROVED). The fixed-team
proofs of 5 Nov are kept in `Proofs.lean` with the suffix `_fixed`, over
`amoebaModel axes familyGoal`.

**The next step for every row** is the same: state the obligation over
`model_<variant>` in `MobilityMatters/Survey/LeaderElectionAmoebots/Proofs.lean`, as
`stmt_…`, or prove it.

## The obligations

| # | variant | obligation | kind | paper | the bounds of the survey | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 1 | `deterministic-chirality` | `obligation_Dufoulon2021Efficient_deterministic_chirality_0` | `ClaimT` | [Dufoulon2021Efficient] | time: `O(L_out + D)` | `GoalDeterministicChirality` | NOT STATED — 25 Nov 2026 (audit task 273, `RESULT_NOT_STATED`): DLE/Collect/OBD read and write neighbours' memory and use neighbours' port numbers (p.8); the matter engine has no communication (E1), re-chosen orientations (E2), a head-only view (N2), split pulls (N5), admits expanded starts (E3) and reads may-disconnect at a constant step (N4); not comparable with the paper, not refuted; route: planned #144 + N2, N4, E3, GoalIrrevocable, L_out/D measures. Earlier: PROVED (TEAM 2; GENERATOR LOST THE TIME BOUND) | `TeamShapes.proof_Dufoulon2021Efficient_deterministic_chirality_0_team2` is a lemma, not credit (25 Nov 2026). Earlier note: `TeamShapes.proof_Dufoulon2021Efficient_deterministic_chirality_0_team2` (`ClaimT model_deterministic_chirality (Bound.exact 2) .finite .finite .finite`, `Survey/LeaderElectionAmoebots/TeamShapes.lean`, 6 Nov 2026: the exact-two sub-family of the generated team-from-instance model; the fixed-team proof of 5 Nov is `Proofs.proof_Dufoulon2021Efficient_deterministic_chirality_0_fixed`), with the **two-particle** protocol `twoProgram` (three states; `twoProgram_solves`): from **every** connected, physically valid start of two particles (either may be expanded), under every fair atomic schedule and every choice of local orientations, every run stays connected and from some event on exactly one particle, always the same, is the leader; every particle decides by its second activation (`decided_by_second_activation`, the sense of the declared time `2`). Not degenerate: team `2` (`twoAlgorithm_team`), admitted instances exist and are solved (`twoAlgorithm_solves_pair`). **Not the survey's result**: the generated row (`ClaimT … Bound.finite …`, every positive team) asks for one program for every number of particles, as the survey's algorithm is uniform in `n`; the theorem covers the exact team `2` only; the model's time is the declared `MatterProgram.bound`, which the goal does not read; `L_out`, `D` are not in the model 6 Nov 2026: the generated row's time slot is `Bound.finite` (the source's time is in `L_out`, `L_max`, `D`, which are not measures of the model; `proof/generator-dropped-bounds-2026-11-06.md`). |
| 2 | `randomized-chirality` | `obligation_Derakhshandeh2015Leader_randomized_chirality_0` | `ClaimT` | [Derakhshandeh2015Leader] | time: `O(L_max)` expected | `GoalRandomizedChirality` | NOT STATED — 25 Nov 2026 (audit task 274, `RESULT_NOT_STATED`): not statable faithfully; Thm 2 (p. 11) is an expected O(L_max) in the paper's lockstep cycle model; no bond memory (E1), no coins (matter finding 2), expanded starts (E3), no irrevocable declaration. Earlier: PROVED (TEAM 2), not credit. | (a lemma, not credit: the row is NOT STATED, audit 274) `TeamShapes.proof_Derakhshandeh2015Leader_randomized_chirality_0_team2` (`ClaimT model_randomized_chirality (Bound.exact 2) .finite .finite .finite`, `Survey/LeaderElectionAmoebots/TeamShapes.lean`, 6 Nov 2026: the exact-two sub-family of the generated team-from-instance model; the fixed-team proof of 5 Nov is `Proofs.proof_Derakhshandeh2015Leader_randomized_chirality_0_fixed`), with the **two-particle** protocol `twoProgram` (three states; `twoProgram_solves`): from **every** connected, physically valid start of two particles (either may be expanded), under every fair atomic schedule and every choice of local orientations, every run stays connected and from some event on exactly one particle, always the same, is the leader; every particle decides by its second activation (`decided_by_second_activation`, the sense of the declared time `2`). Not degenerate: team `2` (`twoAlgorithm_team`), admitted instances exist and are solved (`twoAlgorithm_solves_pair`). **Not the survey's result**: the generated row (`ClaimT … Bound.finite …`, every positive team) asks for one program for every number of particles, as the survey's algorithm is uniform in `n`; the theorem covers the exact team `2` only; the model's time is the declared `MatterProgram.bound`, which the goal does not read; the model has no coins, and the protocol is deterministic, so this is the "with certainty" claim for two particles; the expected-time semantics is PENDING 6 Nov 2026: the generated row's time slot is `Bound.finite` (the source's time is in `L_out`, `L_max`, `D`, which are not measures of the model; `proof/generator-dropped-bounds-2026-11-06.md`). |
| 3 | `randomized-chirality` | `obligation_Daymude2017Improved_randomized_chirality_1` | `ClaimT` | [Daymude2017Improved] | time: `O(n)` with high probability | `GoalRandomizedChirality` | NOT STATED — 25 Nov 2026 (audit task 274, `RESULT_NOT_STATED`): not statable faithfully; Cor. 3 (p. 22) O(n) w.h.p.; Cor. 4 (p. 25) O(L+D) with all-particle termination; no bond memory (E1), no coins (matter finding 2), expanded starts (E3), no irrevocable declaration. Earlier: PROVED (TEAM 2), not credit. | (a lemma, not credit: the row is NOT STATED, audit 274) `TeamShapes.proof_Daymude2017Improved_randomized_chirality_1_team2` (`ClaimT model_randomized_chirality (Bound.exact 2) .finite .finite (.bigO fun w => model_randomized_chirality.size w)`, `Survey/LeaderElectionAmoebots/TeamShapes.lean`, 6 Nov 2026: the exact-two sub-family of the generated team-from-instance model; the fixed-team proof of 5 Nov is `Proofs.proof_Daymude2017Improved_randomized_chirality_1_fixed`), with the **two-particle** protocol `twoProgram` (three states; `twoProgram_solves`): from **every** connected, physically valid start of two particles (either may be expanded), under every fair atomic schedule and every choice of local orientations, every run stays connected and from some event on exactly one particle, always the same, is the leader; every particle decides by its second activation (`decided_by_second_activation`, the sense of the declared time `2`). Not degenerate: team `2` (`twoAlgorithm_team`), admitted instances exist and are solved (`twoAlgorithm_solves_pair`). **Not the survey's result**: the generated row (`ClaimT … Bound.finite …`, every positive team) asks for one program for every number of particles, as the survey's algorithm is uniform in `n`; the theorem covers the exact team `2` only; the model's time is the declared `MatterProgram.bound`, which the goal does not read; the bound `O(n)` is met by the declared `2` (`timeHolds_bigO_size`), which is degenerate in this model; the high-probability semantics is PENDING |
| 4 | `deterministic-none` | `obligation_Emek2019Deterministic_deterministic_none_0` | `ClaimT` | [Emek2019Deterministic] | time: `O(L_out n^2)` | `GoalDeterministicNone` | NOT STATED — 25 Nov 2026 (audit task 273, `RESULT_NOT_STATED`): per-port neighbour Read/Write (p.5-6), per-node state of expanded particles, atomic push/pull under permanent connectivity (p.6); engine E1, N2, N5, E2, E3; not comparable, not refuted; route: planned #144 + N2, N5, E3, GoalIrrevocable, L_out measure. Earlier: PROVED (TEAM 2; GENERATOR LOST THE TIME BOUND) | `TeamShapes.proof_Emek2019Deterministic_deterministic_none_0_team2`: lemma only, not credit (25 Nov 2026). Earlier note: `TeamShapes.proof_Emek2019Deterministic_deterministic_none_0_team2` (`ClaimT model_deterministic_none (Bound.exact 2) .finite .finite .finite`, `Survey/LeaderElectionAmoebots/TeamShapes.lean`, 6 Nov 2026: the exact-two sub-family of the generated team-from-instance model; the fixed-team proof of 5 Nov is `Proofs.proof_Emek2019Deterministic_deterministic_none_0_fixed`), with the **two-particle** protocol `twoProgram` (three states; `twoProgram_solves`): from **every** connected, physically valid start of two particles (either may be expanded), under every fair atomic schedule and every choice of local orientations, every run stays connected and from some event on exactly one particle, always the same, is the leader; every particle decides by its second activation (`decided_by_second_activation`, the sense of the declared time `2`). Not degenerate: team `2` (`twoAlgorithm_team`), admitted instances exist and are solved (`twoAlgorithm_solves_pair`). **Not the survey's result**: the generated row (`ClaimT … Bound.finite …`, every positive team) asks for one program for every number of particles, as the survey's algorithm is uniform in `n`; the theorem covers the exact team `2` only; the model's time is the declared `MatterProgram.bound`, which the goal does not read; no orientation is needed by the protocol 6 Nov 2026: the generated row's time slot is `Bound.finite` (the source's time is in `L_out`, `L_max`, `D`, which are not measures of the model; `proof/generator-dropped-bounds-2026-11-06.md`). |
| 5 | `silbot` | `obligation_DAngelo2020Silent_silbot_0` | `ClaimT` | [DAngelo2020Silent] | time: `O(n)` | `GoalSilbot` | PROVED (`SilbotLesc.obligation_DAngelo2020Silent_silbot_0_proved`) — hub task 940, accepted 29 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 29 Nov 2026 (hub task 145 2b: stated over the SILBOT model `Silbot.model _ Silbot.leaderReading`, goal `GoalSilbotLeaders` with `leader := contracted` (`Silbot.leaderAt_iff`), 2-hop view, contracted start; N1 does not apply). Earlier: NOT STATED — 25 Nov 2026 (audit task 275, `RESULT_NOT_STATED`, Lean aafdd9834): false over the generated model by N1 (task 273, `ObliviousNoElection.not_solves_of_oblivious`); LESC (Thm 1, p. 207624) reads a 2-hop view and has committed SILBOT moves (engine finding SILBOT), and its leaders are "one, two or three mutually adjacent" contracted particles (Def. 1, p. 207623); restated after planned #145 and the goal fix (`GoalSilbotLeaders`, `leader := contracted`). Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; the goal of the variant is the **SILBOT** reading (one, two or three mutually adjacent leaders), and the paper's preconditions (2-hop view, deeply simply connected initial configuration) are preconditions of the obligation |
| 6 | `silbot-holes` | `obligation_DAngelo2020Silent_silbot_holes_0` | `ClaimT` | [DAngelo2020Silent] | time: `O(n^2)` | `GoalSilbotHoles` | NOT STATED — 25 Nov 2026 (audit task 275, `RESULT_NOT_STATED`, Lean aafdd9834): for the same reasons as row 5; CHLE (Thm 3, p. 207630) also needs exterior awareness (Def. 3, p. 207629), which is not an assumption of the variant; the survey split is pending (user decision). Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; the paper's precondition "exterior awareness" (a particle tells an empty node in a hole from an exterior empty node) is a precondition of the obligation |
| 7 | `silbot-holes` | `obligation_optimal_time_silbot_holes` | `QuestionT` | [DAngelo2020Silent] | time: *impossible* (Theorem 2) | `GoalSilbotHoles` | NOT STATED — 25 Nov 2026 (audit task 275, `RESULT_NOT_STATED`, Lean aafdd9834): holds over the model only by N1, so it would be a vacuous PROVED; Thm 2 (p. 207628) does not transfer, because Lean programs may revoke; it contradicts row 6 over one model. Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; the preconditions of the survey's lower bound (a configuration with a hole in which groups of particles have identical 2-hop views, the adversary activates each such set simultaneously, the system must stay connected) are preconditions of the obligation |
| 8 | `chirality-no-holes` | `obligation_Gastineau2019Leader_chirality_no_holes_0` | `ClaimT` | [Gastineau2019Leader] | time: `O(n)` | `GoalChiralityNoHoles` | NOT STATED — 23 Nov 2026 (audit task 272, `RESULT_NOT_STATED`): S-contraction reads neighbours' states (p.4); the engine has no communication (E1); false over the generated model by E1 (T272.rows_false). Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved |
| 9 | `chirality-no-holes` | `obligation_optimal_moves_chirality_no_holes` | `ClaimT` | — | moves: tight (`0`, "No moves") | `GoalChiralityNoHoles` | NOT STATED — 23 Nov 2026 (audit task 272, `RESULT_NOT_STATED`): S-contraction reads neighbours' states (p.4); the engine has no communication (E1); false over the generated model by E1 (T272.rows_false). Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; the generator maps the survey's measure `moves` onto the **time** of the model (the work of an amoebot is its time), so the obligation reads `Claim M finite finite finite (Bound.exact 0)`; the measure itself is `Survey.LeaderElectionAmoebots.MovesTotal`, and `movesTotal_eq_zero_of_stationary` is the sense in which a stationary election performs no move |
| 10 | `stationary-chirality` | `obligation_Bazzi2019Stationary_stationary_chirality_0` | `ClaimT` | [Bazzi2019Stationary] | time: `O(n^2)`, **up to six** leaders | `BazziStationaryRuntime.UpperSolves` (one stable leader orbit at the start's maximal free rotation order) | PROVED (`StationaryChiralityBazzi.obligation_Bazzi2019Stationary_stationary_chirality_0`) (REVIEWED MODEL: `model_stationary_chirality_bazzi`) — hub task 6296, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 8 Dec 2026 (hub task #2982, coordinator 2b): restated (`RESULT_RESTATED`) over `model_stationary_chirality_bazzi` (`BazziStationaryRuntime.upperModel`: fixed private clockwise frames, reciprocal ports, separate atomic reads and owner-only writes, fair activation epochs); `ClaimT M … (Bound.bigO (team^2))`; the paper states the quadratic bound without proof and the code/stretches upper bridge is a proof obligation. Earlier: NOT STATED (25 Nov 2026, audit task 276: false over the generic model by §5.3) | `_at_model` pin `obligation_Bazzi2019Stationary_stationary_chirality_0_at_model` (Formalization/Bound/LeaderElectionAmoebots/StationaryChirality.lean) |
| 11 | `stationary-chirality` | `obligation_optimal_moves_stationary_chirality` | `ClaimT` | — | moves: tight (`0`, "No moves") | `GoalStationaryChirality` | NOT STATED — 25 Nov 2026 (audit task 276, `RESULT_NOT_STATED`): stated on the time slot (M1) and false by §5.3 (`Proofs.not_solves_pair_weak`); retired (#151 drops it), restated on `M.onMoves` after the follow-ups. Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; see row 9 |
| 12 | `stationary-direction` | `obligation_Chalopin2026Stationary_stationary_direction_0` | `ClaimT` | [Chalopin2026Stationary] | time: `O(n^3)` | `GoalStationaryDirection` | NOT STATED — 25 Nov 2026 (audit task 276, `RESULT_NOT_STATED`): [Chalopin2026Stationary] passes messages between neighbours with known ports (p.4) and detects common chirality by them (Notes 1-3); the engine has no communication (E1), re-chosen chirality (E2), expanded starts (E3), and no irrevocability or silence (G1). False over the generated model by E1: the twin configuration (16 contracted particles with a one-node hole, reflection-symmetric about a row, whose twins have equal views under a fixed common direction; argued in audit 276, views checked by the reviewer). Restated after #144 and the per-variant-goal task #1376 (silent, irrevocable goal). Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; the result has only *implicit* termination, so the **explicit termination** is a precondition of the obligation and not part of the goal |
| 13 | `stationary-direction` | `obligation_lb_Chalopin2026Stationary_stationary_direction_0` | `QuestionT` | [Chalopin2026Stationary] | time: *explicit termination impossible* (Theorem 1) | `GoalStationaryDirection` | PROVED (`StationaryDirectionRemaining.obligation_lb_Chalopin2026Stationary_stationary_direction_0_at_model`) (REVIEWED MODEL: `model_stationary_direction_explicit_sync`) — hub task 943, accepted 12 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'); restated on explicit termination by hub task 2983. Earlier: NOT STATED — 25 Nov 2026 (audit task 276, `RESULT_NOT_STATED`): Theorem 1 (p.6) is about explicit termination; the generated `QuestionT` on the family goal says that no algorithm elects even implicitly, which contradicts the paper's §5-6. It is true over the model only by E1, so it would be a vacuous PROVED and is not booked. Generator cause T1 (`impossible_prop` does not read the bound); restated on a terminating goal after the follow-ups (#1376). Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; the preconditions (deterministic algorithms, a configuration with obstacles, a common direction and no chirality) are preconditions of the obligation |
| 14 | `stationary-direction` | `obligation_optimal_moves_stationary_direction` | `ClaimT` | — | moves: tight (`0`, "No moves") | `GoalStationaryDirection` | NOT STATED — 25 Nov 2026 (audit task 276, `RESULT_NOT_STATED`): stated on the time slot (M1) and false by E1 (twin configuration); retired (#151 drops it). Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; see row 9 |
| 15 | `asynchronous` | `obligation_Briones2023Asynchronous_asynchronous_0` | `ClaimT` | [Briones2023Asynchronous] | time: finite (the runtime is not analysed) | `GoalAsynchronous` | NOT STATED — 23 Nov 2026 (audit task 272, `RESULT_NOT_STATED`): Cor. 6 needs neighbour Read/Write, persistent orientations and Lock isolation, which the matter engine lacks (E1, E2, E4); the generated ClaimT was false over the generated model by E1 (T272.rows_false). Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; the **unfair asynchronous adversary** and the relation between its activations and the rounds of the engine are PENDING (`MobilityMatters/Matter/LCM.lean`) |
| 16 | `asynchronous` | `obligation_optimal_moves_asynchronous` | `ClaimT` | — | moves: tight (`0`, "No moves") | `GoalAsynchronous` | NOT STATED — 23 Nov 2026 (audit task 272, `RESULT_NOT_STATED`): Cor. 6 needs neighbour Read/Write, persistent orientations and Lock isolation, which the matter engine lacks (E1, E2, E4); the generated ClaimT was false over the generated model by E1 (T272.rows_false). Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; see row 9 |
| 17 | `oblivious-direction` | `obligation_Chalopin2026Holes_oblivious_direction_0` | `HolesRuntime.ClaimHoles` | [Chalopin2026Holes] | time: finite | `VariantGoals.Holes.Goal` | PROVED (`ObliviousDirectionHoles.obligation_Chalopin2026Holes_oblivious_direction_0`) — hub task 6295, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). The witness `alg` is Algorithm 1 (p. 10) modified: C2 restricted and one rule `h5` added; nothing is claimed for the unmodified Algorithm 1. The leader test covers both endpoints of an expanded particle. Earlier: STATED ONLY — 8 Dec 2026 (hub task #2981 2b): restated as `MobilityMatters.Assemble.Matter.HolesRuntime.ClaimHoles` (N2 view with the pairing bit, N3 atomic move, common compass, unfair sequential scheduler; Thm 1 p. 17); was NOT STATED since 25 Nov (task 273: false over the generated model by N1, `ObliviousNoElection.not_claimT_oblivious_direction`, still true of `model_oblivious_direction`). | the paper's precondition (unfair sequential scheduler with atomic moves) and the **self-stabilising** requirement are read by the #2981 runtime; no model parameter |
| 18 | `sequential-stationary` | `obligation_Briones2023Asynchronous_sequential_stationary_0` | `ClaimT` | [Briones2023Asynchronous] | time: `O(n)` | `GoalSequentialStationary` | PROVED (`SequentialStationaryRemaining.obligation_Briones2023Asynchronous_sequential_stationary_0`) (REVIEWED MODEL: `model_sequential_stationary_briones`) — hub task 945, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 23 Dec 2026 (generator 2b of hub task 3734): stated at `model_sequential_stationary_briones` (`Assemble/Matter/SequentialStationaryRuntime.lean`: 2D, persistent assorted frames, public memory with neighbour Read/Write, contracted starts, activation epochs, `GoalIrrevocable`). The scheduler is fair sequential; the paper's adversary is unfair (p. 4), so a proof does not by itself give the paper's theorem. Earlier: NOT STATED — 25 Nov 2026 (audit task 275, `RESULT_NOT_STATED`, Lean aafdd9834): false over the model by E1 (`T275.rows_false`): Thm 3 and Cor. 4 need neighbour Read/Write and persistent orientations (p. 3); restated after the E1/E2 follow-up (planned #144) with `GoalIrrevocable` and `InitiallyContracted`. Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; the paper's precondition (unfair sequential adversary) is a precondition of the obligation |
| 19 | `sequential-stationary` | `obligation_optimal_moves_sequential_stationary` | `ClaimT` | — | moves: tight (`0`, "No moves") | `GoalSequentialStationary` | NOT STATED — 23 Dec 2026 (coordinator ruling, hub task 3734): a program of the source runtime cannot move, so the bound 0 holds for every program and the row would be vacuous. Earlier: NOT STATED — 25 Nov 2026 (audit task 275, `RESULT_NOT_STATED`, Lean aafdd9834): false over the model by E1 (`T275.rows_false`); stated on the time slot (M1); restated after the E1/E2 follow-up and then reads `M.onMoves`. Earlier: STATED ONLY | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; see row 9 |
| 20 | `self-stabilising` | `obligation_Chalopin2025SelfStab_self_stabilising_0` | `ClaimT` | [Chalopin2025SelfStab] | time: finite | `GoalSelfStabilising` | NOT STATED — 25 Nov 2026 (audit task 274, `RESULT_NOT_STATED`): false over the model by E1 (a two-particle simply connected line, frames a half-turn apart, no neighbour reads), not a refutation of the paper; also not faithful (arbitrary initial registers, neighbour reads with reverse ports, Gouda fairness, silent unique-sink goal). | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; the preconditions (Gouda-fair scheduler, self-stabilising from any initial memory) are preconditions of the obligation |
| 21 | `self-stabilising` | `obligation_optimal_moves_self_stabilising` | `ClaimT` | — | moves: tight (`0`, "No moves") | `GoalSelfStabilising` | NOT STATED — 25 Nov 2026 (audit task 274, `RESULT_NOT_STATED`): false over the model by E1 (a two-particle simply connected line, frames a half-turn apart, no neighbour reads), not a refutation of the paper; also not faithful (arbitrary initial registers, neighbour reads with reverse ports, Gouda fairness, silent unique-sink goal). The row was stated on the time slot and is retired (#151). | the model of the variant exists (`model_<variant>`), but the obligation is not instantiated over it and is not proved; see row 9 |

### Row of the `Question` audit (24 October)

The survey's lower bound of [Bazzi2019Stationary] for the variant `stationary-chirality` is
now generated (the table above predates it); it is stated on the class of the instances of
**two** particles (`QuestionOn`, from the table `QUESTION_ON` of `scripts/formalize.py`):
the plain `Question` was false in every model of the variant, since one particle always
elects itself, and two adjacent particles are the survey's (and the paper's, §6)
configuration with 2-fold symmetry.

| # | variant | obligation | kind | paper | the bounds of the survey | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 10a | `stationary-chirality` | `obligation_lb_Bazzi2019Stationary_stationary_chirality_0` | `QuestionOn` on `SymmetricStart` (since 8 Dec 2026, hub task #2982; earlier `QuestionOnT`, exact team `2`) | [Bazzi2019Stationary] | time: *unique leader impossible* on a configuration with `k`-fold symmetry, `k ∈ {2, 3, 6}`, under the weak scheduler (§5.3) | `BazziStationaryRuntime.LowerSolves` (`FewerGoal k` at the start's symmetricity `k`) | PROVED | 8 Dec 2026 (hub task #2982, coordinator 2b): the row is bound to `model_stationary_chirality_bazzi_fewer` (`BazziStationaryRuntime.lowerModel`) with `instances := SymmetricStart`; `Rows.BazziLower.obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model` (from `BazziStationaryRuntime.lower_impossible`: an equivariant fair read-all/write-all run defeats every program on every symmetric start) and the class witness `Rows.BazziLower.obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model_inhabited` (`lowerModel_inhabited`, the contracted adjacent pair), `Survey/LeaderElectionAmoebots/Rows/BazziLower.lean`. The historical exact-two statement is kept as `Claims.leader_election_amoebots.legacy_bazzi_exact_two`, proved by `TeamShapes.proof_bazzi_legacy_exact_two` (renamed from `TeamShapes.proof_lb_Bazzi2019Stationary_stationary_chirality_0`). Earlier note: `TeamShapes.proof_lb_Bazzi2019Stationary_stationary_chirality_0` over `model_stationary_chirality` (`Survey/LeaderElectionAmoebots/TeamShapes.lean`, 6 Nov 2026: the generated row `QuestionOnT M (fun _ => True) (Bound.exact 2) …` of the team-from-instance model, carried over by `questionOn_exact_transfer` from the fixed-team proof `Proofs.proof_lb_Bazzi2019Stationary_stationary_chirality_0_fixed` of 5 Nov), by the paper's argument: two contracted particles side by side (`pairInstance`) are symmetric under the rotation by π, the weak scheduler activates both in every round, the adversary gives them rotated orientations (`symAdv`, chirality kept), so they see the same view (`symView`) and run through the same states; both or neither lead (`not_solves_pair_weak`). The admitted runs are those of the shared asynchronous bridge (`Execution.isFairTrace`); `Solves` now quantifies over every admitted run and `admits` checks the shape, so the two obstacles the earlier note named are gone. The argument does not use that the particles are silent. **Not vacuous**: `TeamShapes.lb_Bazzi2019Stationary_stationary_chirality_0_met` (`QuestionOnT.Met`, a uniform program on the exact team `2`): "lead iff expanded" (`ownProgram`) solves the asymmetric start of one contracted and one expanded particle under every weak run (`ownProgram_solves_asym`) W1 (audit 276): the `.Met` witness uses an expanded start (E3; Bazzi p.4 'each particle initially occupies one cell'). With contracted starts the class has no solvable instance, as §5.3 says. The credit rests on the proof and on `Inhabited` (`pairInstance`, contracted). The contracted-starts task (#144) replaces the witness by an `Inhabited` theorem and a 3-particle-line witness. |

Rows 1–21 are the **21 obligations** of the family; the five **open questions** of the
survey for the family are the rows below, and they are recorded in
`Claims.leader_election_amoebots` as `open_…` (the generator states no proposition for
a question that names no measure the model can state).

| # | variant | open question | Lean name | goal (Lean) | status |
|---|---|---|---|---|---|
| 22 | `deterministic-chirality` | Fast deterministic leader election under weaker (non-atomic) schedulers, and without letting the system disconnect | `open_deterministic_chirality_leader_election_amoebots_0` | `GoalDeterministicChirality` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY |
| 23 | `deterministic-none` | Deterministic leader election without chirality in linear time | `open_deterministic_none_leader_election_amoebots_0` | `GoalDeterministicNone` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY |
| 24 | `silbot-holes` | Can SILBOT particles elect leaders from configurations with holes if the system may disconnect temporarily, without exterior awareness? | `open_silbot_holes_leader_election_amoebots_0` | `GoalSilbotHoles` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY. Audit task 275 (25 Nov 2026): source: the survey's own question, grounded in [DAngelo2020Silent] §V p. 207628; FAITHFUL as text |
| 25 | `stationary-chirality` | Prove, or improve, the $O(n^2)$-round bound of [Bazzi2019Stationary], which the paper states without proof, and give a lower bound on rounds. | `open_stationary_chirality_leader_election_amoebots_0` | `GoalStationaryChirality` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). 25 Nov 2026 (audit task 276): text only, FAITHFUL (the survey's own question, grounded in abstract p.1 and Table 1 p.3); the 11 Nov placeholder question text replaced |
| 26 | `asynchronous` | Deterministic leader election in `O(L_out + D)` rounds under a weaker scheduler | `open_asynchronous_leader_election_amoebots_0` | `GoalAsynchronous` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY. 23 Nov 2026 (audit task 272): text only, faithful; the Dufoulon open question should be re-placed under a moving variant (survey data). |

## The bounds that the generator kept as text

The **optimality** claims that the survey records as *unknown* or as a *gap* are
recorded in `Claims.leader_election_amoebots` as comments only, because the survey
states no proposition for them: the measure `time` is unknown for
`deterministic-chirality`, `randomized-chirality`, `silbot`, `chirality-no-holes`,
`stationary-chirality`, `stationary-direction`, `asynchronous`, `oblivious-direction`,
`sequential-stationary` and `self-stabilising`, and a *gap* for `deterministic-none`;
the measure `moves` is unknown for `deterministic-chirality`,
`randomized-chirality`, `deterministic-none`, `silbot`, `silbot-holes` and
`oblivious-direction`.  The time of the variant `silbot-holes` is *not* among them:
the survey records it as *impossible*.  That record (row 7) is NOT STATED by audit task
275: over the model it holds only by N1, and Thm 2 does not transfer.  One
**lower bound** is also text only: the impossibility of
[DAngelo2020Silent] (Theorem 2) for the variant `silbot-holes`, whose preconditions
(the system must stay connected, a configuration with a hole in which groups of
particles have identical 2-hop views) restrict it to a sub-family of the instances, so
the model cannot state it; the survey's own words are in the generated file (row 7,
the plain `Question`, is NOT STATED since audit task 275).

The two measures these bounds speak of are formalised nonetheless, as `ElectionTime`
and `MovesTotal` (with `MovesIn`), in `MobilityMatters/Survey/LeaderElectionAmoebots/Goal.lean`.

## What is missing, in one place

* the **statement of each obligation over the model of its variant** (`stmt_…` in
  `MobilityMatters/Survey/LeaderElectionAmoebots/Proofs.lean`), and its proof: the
  variant models exist -- `model_<variant> : Formalization.Model`, one per variant, in
  `MobilityMatters/Survey/LeaderElectionAmoebots/Models.lean`, checked by
  `model_<variant>_assumptions` -- but nothing of the family is stated over a model yet;
* the **assembler** of the model *programmable matter*, from which the models of the
  variants are built, exists (`MobilityMatters/Assemble/Matter.lean`); what it does not
  read yet is listed below;
* the **rounds of the amoebot model**: the survey's round is "an interval of time in
  which every particle is activated at least once", and the relation between those
  rounds and the rounds of the Look–Compute–Move engine is PENDING,
  `MobilityMatters/Matter/LCM.lean` (the engine's `Execution` is round-based, while
  the amoebot model is activation-based);
* the **randomized engine**: the coins of the particles and the probability semantics
  of the guarantees of [Derakhshandeh2015Leader] and [Daymude2017Improved]: PENDING,
  `MobilityMatters/Common/Round.lean`;
* the **boundaries** of a configuration -- the **outer boundary** of length `L_out`,
  the boundary of a **hole**, and the longest boundary `L_max` -- PENDING,
  `MobilityMatters/Matter/Amoebots.lean`; the diameter `D` of the configuration is
  already there (`Survey.LeaderElectionAmoebots.diameter`);
* the **preconditions** the papers state and the survey records as such: the 2-hop
  view and the *exterior awareness* of [DAngelo2020Silent], the *self-stabilising*
  requirement of [Chalopin2025SelfStab] and [Chalopin2026Holes], the *implicit
  termination* of [Chalopin2026Stationary], and the fairness conditions of
  [Briones2023Asynchronous] and [Chalopin2025SelfStab].  They are hypotheses of the
  obligations, not parts of the model.

## What is proved

Only the *goal* and its *measures*, in
`MobilityMatters/Survey/LeaderElectionAmoebots/Goal.lean`:

* the goal of the family **is** the spec predicate `Specs.ElectsParticleLeader`
  (`goal_iff_spec`), and it is the temporal goal of `MobilityMatters.Common.Goals`
  (`goal_iff_goalForever`: the election holds for ever with the same leader);
* the readings are ordered: a unique leader gives at most `k` leaders for every
  `k ≥ 1` (`goal_imp_goalAtMost`), and the SILBOT goal gives at most three leaders
  (`goalSilbot_imp_goalAtMost`);
* the readings are also **distinct**: the reading "at most `k` leaders" does not imply
  the goal of the family -- two leaders are allowed by the first and not by the second
  (`not_goalAtMost_imp_goal`, with the counterexample `not_goal_twoLeaders` on the run
  `someLeaderRun 2`, which does meet the reading, `someLeaderRun_two_goalAtMost`) --
  and the SILBOT reading does not imply it either, since it asks for more than the
  number of leaders: every particle that is not the leader must be **expanded**
  (`not_goalSilbotLeaders_of_oneLeader`, on the run `oneLeaderRun`, which does meet the
  goal of the family, `goal_oneLeaderRun`); the **symmetry obstruction** holds for the
  reading "at most `k` leaders" as well (`not_goalAtMost_of_agreeing`): if all the
  particles believe the same thing, they all claim the leadership at once, or none of
  them does;
* the goal on an execution of the Look–Compute–Move engine: `amoebaRun` (the belief of
  the particles and their shape, read off the amoebot system of
  `MobilityMatters/Matter/LCM.lean`) and `ExecutionGoal`, with
  `executionGoal_of_flag`;
* the **time measure** `ElectionTime` is the time of first success of
  `Common/Goals.lean`, with `electionTime_spec`, `electionTime_min` and
  `electionTime_le_iff`; the **moves measure** is `MovesIn` and `MovesTotal`, with
  `movesTotal_eq_zero_of_stationary` (a stationary election performs no move) and
  `le_diameter` (the diameter of a configuration bounds the distance between two of its
  nodes);
* the **defaults** of the family: the assumptions the survey records for the standard
  variant `deterministic-chirality` (`standardAssumptions`, checked against the
  generated file by `standardAssumptions_agrees` and `standardAssumptions_eq`), the
  level-0 values of the axes a variant does not record (`defaults`), and the
  **ignored axes** of the family (`ignoredAxes`, empty; `defaults_no_ignored_axis`);
  the assumptions of the twelve variants are read off the generated file
  (`Variant.assumptions`, checked by `variantAssumptions_agree`);
* the **sanity lemmas**: every goal of the family is satisfiable on a trivial
  instance -- a single particle, contracted at one node, which is the leader from the
  first round on (`trivial_electsLeader`, `trivial_goalAtMost` and the twelve variant
  lemmas) -- and none of them is trivially true: a run in which every particle claims
  the leadership fails (`not_goal_allLeader`), a run in which no particle claims it
  fails (`not_goal_noLeader`), the SILBOT reading fails when four particles claim the
  leadership (`not_goalSilbot_fourLeaders`), the "up to six leaders" reading fails
  when seven particles claim it (`not_goalStationaryChirality_sevenLeaders`), and the
  symmetry obstruction is `not_goal_of_agreeing` (and, for the reading "at most `k`
  leaders", `not_goalAtMost_of_agreeing`).

Since 5 Nov 2026, also the rows 1–4 (with a team of two) and the lower bound of row 10a,
over the generated models: see the next section.

## Status on 5 November 2026

File: `MobilityMatters/Survey/LeaderElectionAmoebots/Proofs.lean` (imports `Models.lean`
only; it is **not yet imported by `MobilityMatters.lean`**, which the coordinator owns:
add `import MobilityMatters.Survey.LeaderElectionAmoebots.Proofs`). Checked with
`lake build MobilityMatters.Survey.LeaderElectionAmoebots.Proofs` (exit 0); the axioms of
every theorem below are `propext`, `Classical.choice`, `Quot.sound`.

**Proved.**

| row | theorem | what it is |
|---|---|---|
| 1 | `proof_Dufoulon2021Efficient_deterministic_chirality_0_fixed` (6 Nov: `TeamShapes.…_team2`; since 25 Nov 2026 a lemma only: row 1 is NOT STATED, audit task 273) | the claim over the fixed-team model of `deterministic-chirality`, with the team-2 protocol |
| 2 | `proof_Derakhshandeh2015Leader_randomized_chirality_0_fixed` (6 Nov: `TeamShapes.…_team2`) | the claim over the fixed-team model of `randomized-chirality`, with the deterministic team-2 protocol (lemma; the row is NOT STATED, audit 274) |
| 3 | `proof_Daymude2017Improved_randomized_chirality_1_fixed` (6 Nov: `TeamShapes.…_team2`) | the same, with the time `O(n)` met by the measured bound of two epochs (lemma; the row is NOT STATED, audit 274) |
| 4 | `proof_Emek2019Deterministic_deterministic_none_0_fixed` (6 Nov: `TeamShapes.…_team2`; since 25 Nov 2026 a lemma only: row 4 is NOT STATED, audit task 273) | the claim over the fixed-team model of `deterministic-none`, with the team-2 protocol |
| 10a | `proof_lb_Bazzi2019Stationary_stationary_chirality_0_fixed` (6 Nov: `TeamShapes.proof_lb_Bazzi2019Stationary_stationary_chirality_0`, the generated row) | the survey's symmetry lower bound, by the paper's argument; met: `lb_Bazzi2019Stationary_stationary_chirality_0_met_fixed` (6 Nov: `TeamShapes.lb_Bazzi2019Stationary_stationary_chirality_0_met`) |

(The theorem names of this table were renamed on 6 Nov 2026, when the generated models
became team-from-instance; see *Generator switch* above.)

The protocol of rows 1–4 (`twoProgram`, states undecided/leader/follower): a contracted
undecided particle that sees an expanded neighbour follows, otherwise it expands into an
empty node and leads; an expanded undecided particle that sees a contracted neighbour at its
head leads, one that sees an expanded neighbour there contracts into its head, one that sees
nobody there contracts into its tail; decided particles never move. The invariant (`Inv`):
the two particles touch, a leader is expanded and a follower contracted, there are never two
followers, and a leader's partner is a follower or an undecided contracted particle beside
the leader's head. It is preserved by every activation (`inv_step`), and a particle decides
by its second activation (`decided_by_second_activation`). The witness is genuine (two
anonymous particles break their symmetry by movement, under every fair activation order and
every orientation), but it is **a team of two**: the model's `Claim` is per team, so it cannot
tell the survey's uniform algorithm from this one. Booking these rows as results of the
survey is the coordinator's call; they are marked PROVED (TEAM 2).

**Why the other rows stay STATED ONLY** (each is a property of the generated model, not a
result; nothing is refuted in Lean):

* **The particles are silent** (`MatterProgram.toAlgorithm`: "the flags a particle writes on
  the incident edges are not read back by the engine"). Stationary particles then never
  communicate. Two adjacent contracted particles get the same view for ever, since the
  adversary may rotate their labels (or the line of `n ≥ 4` particles, or the triangle of
  three, when the orientation is `none` or `chirality`). So under the atomic schedulers no
  algorithm of a team `≥ 2` solves every admitted instance, and the only witness of the
  stationary claims is the one-particle solver, which is degenerate. This blocks rows 8, 9,
  10, 11, 12, 14, 15, 16, 18 and 19 (rows 20 and 21 and the two `randomized-stationary` rows
  are NOT STATED since audit task 274, 25 Nov 2026). For `stationary-direction` (rows 12-14) the
  two-particle argument does not apply, because a common direction tells the two ends of a
  line apart. The obstruction is a larger start instead: the twin configuration of audit 276,
  16 contracted particles with a one-node hole, symmetric under a reflection fixing direction
  0, with fixed orientations satisfying `CommonDirection`. Twins have equal views, so under
  the round-robin sequential run they stay in equal states and the leaders come in pairs
  (argued in audit 276; views checked by the reviewer). Rows 12-14 are NOT STATED (audit 276). **Assembler change**: route the `constant` memory value through the edge-flag
  engine (`Matter/EdgeFlagEngine.lean`, `EdgeFlags.Program`, whose view carries the
  incoming flags), so that a constant-memory particle reads its neighbours' flags. This is
  in `Assemble/Matter.lean` (`MatterProgram.toAlgorithm`, `MatterGoal.holds/solves`) and is
  shared by every amoebot family, so it was not done here.
* **Oblivious particles have one state** (`MatterProgram.Admissible`, `.oblivious`: `k ≤ 1`),
  and the goal reads the leadership from the state (`MatterTask .leaderElection`:
  `ExecutionGoal e p.leader`). For a team `≥ 2` every particle believes the same thing at
  all times, so the election fails for every algorithm (`not_goal_of_agreeing`). This blocks
  rows 5, 6 (`silbot`, `silbot-holes`) and 17 (`oblivious-direction`). SILBOT's leaders are
  read off the **configuration** (a contracted particle whose neighbours are expanded,
  [DAngelo2020Silent]). **Assembler change**: for `memory = oblivious`, read the leaders
  from the shapes (e.g. `leader t i := contracted i`), and use the variant's reading:
  `GoalSilbotLeaders` for `silbot`/`silbot-holes`. Proved generically by hub task 273
  (`ObliviousNoElection.not_solves_of_oblivious`, N1). Rows 5–7 are NOT STATED by task 275 and are
  restated after the planned task 145 and this assembler change (`GoalSilbotLeaders`,
  `leader := contracted`, at most three leaders).
* **The readings of the variants are not in the model**: `familyGoal` (exactly one leader)
  is used for every variant, while `silbot`, `silbot-holes` ask for one to three mutually
  adjacent leaders and `stationary-chirality` (row 10) for at most six (`GoalAtMost 6`).
  `MatterGoal` has no field for the reading. **Generator/assembler change**: a reading field
  in `MatterGoal` (or a variant-indexed `MatterTask .leaderElection`), routed by
  `scripts/generate_models.py` from the table in the docstring of `Goal.lean`.
* **The time is declared, not measured**: `time alg _ := alg.2.2.1.bound`, and the goal
  does not read it (except as the last time of `ConnectedAtEnds`). Every `O(·)` time bound of
  the family is met by any constant, and the `moves` rows (`Bound.exact 0` on the time) by
  `bound := 0`. **Assembler change**: require the election by round `bound`
  (`ElectionTime ≤ bound`) in `MatterGoal.solves`, with rounds counted as the survey does.
* **The two plain `Question` rows** (7, `obligation_optimal_time_silbot_holes`; 13,
  `obligation_lb_Chalopin2026Stationary_stationary_direction_0`) were false over the
  fixed-team model because of the one-particle solver (it solves every instance it admits).
  Since 6 Nov 2026 they are `QuestionT` over the team-from-instance model: a program must
  solve every admitted team, so the one-particle solver is no longer a counterexample; they
  are not proved. Row 13 also needs *explicit termination*, which the goal does not have. NOT STATED by audit 276: true over the model only by E1; Theorem 1 is about explicit termination (T1).
  Row 7 is NOT STATED since audit task 275 (25 Nov 2026): over the model it holds only by N1,
  a vacuous reading.
* **Randomized rows** (2, 3 and `randomized-stationary`): the model has no coins; rows 2–3
  are proved only in the deterministic, "with certainty" reading.

[Derakhshandeh2015Leader]: https://arxiv.org/abs/1503.07991
[Daymude2017Improved]: https://arxiv.org/abs/1701.03616
[Emek2019Deterministic]: https://arxiv.org/abs/1905.00580
[DAngelo2020Silent]: https://doi.org/10.1109/ACCESS.2020.3038174
[Dufoulon2021Efficient]: https://arxiv.org/abs/2106.01108
[Bazzi2019Stationary]: https://doi.org/10.1007/978-3-030-34992-9_3
[Gastineau2019Leader]: https://arxiv.org/abs/1807.10461
[Briones2023Asynchronous]: https://arxiv.org/abs/2205.15412
[Chalopin2025SelfStab]: https://arxiv.org/abs/2408.08775
[Chalopin2026Stationary]: https://arxiv.org/abs/2402.10582
[Chalopin2026Holes]: https://arxiv.org/abs/2507.20201

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Feldmann2022Coordinating_circuits_0` | `circuits` | The survey records leader election amoebots [Feldmann2022Coordinating] with $O(\log n)$ time. | NOT STATED — 23 Nov 2026 (audit task 272, `RESULT_NOT_STATED`): no model (no circuits, no synchronous scheduler, randomised w.h.p.). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Warner2026FaultTolerant_randomized_stationary_0` | `randomized-stationary` | The survey records leader election amoebots [Warner2026FaultTolerant] with $O(n\log n)$ time. | NOT STATED — 25 Nov 2026 (audit task 274, `RESULT_NOT_STATED`): false over the model by E1 (two-particle line), not a refutation of the paper; also not faithful (§3.2 O(n log n) runtime w.h.p. after the last crash, unit unspecified, no proof; coins, neighbour reads and relative orientations, crash-recovery NOT FORMALISED, FCC). |
| `obligation_Warner2026Leader_circuits_1` | `circuits` | The survey records leader election amoebots [Warner2026Leader] with $O(\log n)$ time. | NOT STATED — 23 Nov 2026 (audit task 272, `RESULT_NOT_STATED`): no model (no circuits, no synchronous scheduler, randomised w.h.p.). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_moves_circuits` | `circuits` | the measure `moves` of the variant "Stationary, reconfigurable circuits, synchronous, randomized" is tight. No moves. | NOT STATED — 23 Nov 2026 (audit task 272, `RESULT_NOT_STATED`): no model (no circuits, no synchronous scheduler, randomised w.h.p.). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_moves_randomized_stationary` | `randomized-stationary` | the measure `moves` of the variant "Stationary, randomized, sequential, holes allowed" is tight. No moves. | NOT STATED — 25 Nov 2026 (audit task 274, `RESULT_NOT_STATED`): false over the model by E1 (two-particle line), not a refutation of the paper; also not faithful (§3.2 O(n log n) runtime w.h.p. after the last crash, unit unspecified, no proof; coins, neighbour reads and relative orientations, crash-recovery NOT FORMALISED, FCC). The moves row is retired (#151). |
| `open_circuits_leader_election_amoebots_0` | `circuits` | Give a lower bound on the rounds needed to elect a leader with circuits; neither paper read proves one. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). 23 Nov 2026 (audit task 272): text only, faithful. |
| `open_randomized_stationary_leader_election_amoebots_0` | `randomized-stationary` | Prove the $O(n\log n)$ bound with high probability that [Warner2026FaultTolerant] states without proof, and give a lower bound on rounds. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_randomized_stationary_leader_election_amoebots_1` | `randomized-stationary` | Can stationary randomized particles without a common orientation elect a unique leader on configurations with holes under the strong or the weak scheduler, which let several particles act at the same time? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_stationary_chirality_leader_election_amoebots_1` | `stationary-chirality` | Elect a bounded number of leaders deterministically, without moving, under the weak scheduler and without chirality, on configurations with holes; Bazzi and Briones conjecture that it is possible [Bazzi2019Stationary]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). 25 Nov 2026 (audit task 276): text only, FAITHFUL (Bazzi §6 p.15). |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_Feldmann2022Coordinating_circuits_0`, `obligation_Warner2026Leader_circuits_1`, `obligation_optimal_moves_circuits`, `obligation_DAngelo2020Silent_silbot_0`, `obligation_DAngelo2020Silent_silbot_holes_0`, `obligation_optimal_time_silbot_holes`, `obligation_Gastineau2019Leader_chirality_no_holes_0`, `obligation_optimal_moves_chirality_no_holes`, `obligation_Bazzi2019Stationary_stationary_chirality_0`, `obligation_optimal_moves_stationary_chirality`, `obligation_Chalopin2026Stationary_stationary_direction_0`, `obligation_lb_Chalopin2026Stationary_stationary_direction_0`, `obligation_optimal_moves_stationary_direction`, `obligation_Briones2023Asynchronous_asynchronous_0`, `obligation_optimal_moves_asynchronous`, `obligation_Chalopin2026Holes_oblivious_direction_0`, `obligation_Briones2023Asynchronous_sequential_stationary_0`, `obligation_optimal_moves_sequential_stationary`, `obligation_Chalopin2025SelfStab_self_stabilising_0`, `obligation_optimal_moves_self_stabilising`.
Since 23 Nov 2026 (audit task 272) seven of these are **NOT STATED** (`RESULT_NOT_STATED` of `scripts/formalize.py`): `obligation_Gastineau2019Leader_chirality_no_holes_0`, `obligation_optimal_moves_chirality_no_holes`, `obligation_Briones2023Asynchronous_asynchronous_0`, `obligation_optimal_moves_asynchronous` (false over the generated model by E1, T272.rows_false), and `obligation_Feldmann2022Coordinating_circuits_0`, `obligation_Warner2026Leader_circuits_1`, `obligation_optimal_moves_circuits` (no model); see the rows above.

Since 25 Nov 2026 (audit task 273) three more are **NOT STATED**: `obligation_Dufoulon2021Efficient_deterministic_chirality_0`, `obligation_Emek2019Deterministic_deterministic_none_0` (not comparable with the papers: E1, E2, E3, N2, N4, N5; route planned #144) and `obligation_Chalopin2026Holes_oblivious_direction_0` (false over the generated model, `ObliviousNoElection.not_claimT_oblivious_direction`; route: the positional-goal engine/generator task). The optimality rows (moves, time) of these three variants and their two open rows have no declaration (text only) and were found FAITHFUL (sources in the task 273 contract notes).

Since 29 Nov 2026 (hub task 145 2b) `obligation_DAngelo2020Silent_silbot_0` is **STATED ONLY** again, over the SILBOT model (`Silbot.leaderReading`); the `silbot-holes` rows stay NOT STATED (hole binding on the survey-data decision). Since 25 Nov 2026 (audit task 275) five more are **NOT STATED**: `obligation_DAngelo2020Silent_silbot_0`, `obligation_DAngelo2020Silent_silbot_holes_0`, `obligation_optimal_time_silbot_holes` (false or vacuous over the generated models by N1; SILBOT semantics, engine finding SILBOT, route planned #145 and `GoalSilbotLeaders`) and `obligation_Briones2023Asynchronous_sequential_stationary_0`, `obligation_optimal_moves_sequential_stationary` (false over the model by E1; route planned #144).

Since 25 Nov 2026 (audit task 276) five more are **NOT STATED**: `obligation_Bazzi2019Stationary_stationary_chirality_0`, `obligation_optimal_moves_stationary_chirality` (false over the generated model by §5.3, `Proofs.not_solves_pair_weak`; the paper's goal is a symmetry-indexed k-leader set, K1/E6), `obligation_Chalopin2026Stationary_stationary_direction_0`, `obligation_optimal_moves_stationary_direction` (false over the model by E1, twin configuration) and `obligation_lb_Chalopin2026Stationary_stationary_direction_0` (true only by E1; Theorem 1 is about explicit termination, T1). Routes: planned #144 (E1, E3) and the per-variant-goal task #1376 (K1, T1, silent/irrevocable and terminating goals, persistent compass E2). Row 10a stays PROVED (W1 note on its witness). Engine findings K1, T1, W1 in lean-hub/engine_findings.json (matter).

The unrestricted rows need a uniform election protocol and proofs for all admitted teams and runs; the existing two-particle witnesses do not prove them. Circuit and randomized/fault semantics also need a faithful engine. No small-team result is booked here.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

The leader-election model and its team-two and symmetry proofs are unchanged. Randomised expected-time and high-probability semantics remain open; the deterministic team-two witnesses do not prove those guarantees. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.
