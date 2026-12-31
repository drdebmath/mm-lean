# Notes on the `Question` obligations outside gathering / exploration* (23 Oct 2026)

Outcome: **no row discharged**.  Every candidate is blocked by the model, not by difficulty.
No Lean file was changed.  Rule applied: a refutation that comes from the shape of the model
is not a result, so none was written.

| cluster (family) | rows | blocker |
|---|---|---|
| `dynamic` (dispersion) | optimal_memory_dynamic, optimal_time_dynamic | `Question M finite finite finite finite` says no algorithm at all disperses.  The generated model `model_dynamic` has `team := any`, and the one-agent idle program solves every instance it admits (`assemble_dispersion_one_agent_solver`, already in the library), so the claim holds and the Question is false.  The survey means "no algorithm with k >= 5 agents" (a `Needs` on agents).  Generator fix: emit `Needs agents 5` (or a precondition on the team) for impossibility records that carry a team threshold. |
| `silbot` (scattering-amoebots) | lb_Navarra2025Scattering_silbot_0, optimal_time_silbot | The one-particle oblivious program (`admits` = own team) scatters and stops on its only instance, so the Question is false in the model.  The survey's impossibility is for the 1-hop view with arbitrary configurations; `amoebaModel` has no view-radius axis and restricts instances to the algorithm's own team.  Also `amoebaSystem` view is not the 1-hop view of the survey.  Needed: a view-radius axis (1-hop vs 2-hop) and a team lower bound in the claim (n >= 2, or "for every n"). |
| `silbot_holes` (leader-election-amoebots) | optimal_time_silbot_holes | One particle elects itself (leader state, n = 1): Question false.  Needs a team threshold (n >= 2 with a hole, i.e. n >= 6 or a hole-bearing instance) and the 2-hop-identical-views adversary; the model's `MatterGoal.holds` is existential over executions ("can"), so symmetry impossibility (all activations simultaneous) cannot be stated until the goal is a for-all-schedules reading. |
| `silbot_chirality` (shape-formation-amoebots) | optimal_moves/time_silbot_chirality | `MatterInstance.target` is unconstrained, so for every program some admitted instance has an unreachable target; a Question proof would go through ill-formed instances (model shape, not a result).  Needs: target well-formed (|target| = n, connected) in `admits`, and a for-all-schedules goal. |
| `planar` (hybrid-shape-formation) | lb_Gmyr2020Tile_planar_1 | Same ill-formed-target issue; the real statement (Theorem 1: no finite automaton finds a safely removable tile) is about a memory bound on a single agent moving tiles, the matter model has no such agent/tile engine (`amoebaSystem` is amoebots). |
| `async` (uniform-circle-formation) | lb_Flocchini2017Uniform_async_0 | no `Survey/UniformCircleFormation/Models.lean` (family has no model; the plane assembler lacks it).  Missing piece: a model for the family. |
| `anonymous` (gathering-graphs) | lb_Dieudonne2016Anonymous_anonymous_0 | already analysed in `Survey/GatheringGraphs/Proofs.lean`: "detection" in the model is free (output channel), so gathering with detection is not expressed; the earlier vacuous discharge was withdrawn.  Missing: an observable-termination goal (all agents stop simultaneously and know it) and a bound-on-n knowledge axis. |
| `recolourable_cactus` | open_..._0 | skipped (forbidden family). |

Other `Question` rows with a model: `ring_deployment` oriented (see `Survey/RingDeployment/Proofs.lean`:
the one-robot team meets the goal, so the Question is false in the model), `stationary_*`
(leader-election-amoebots: one particle elects itself), `open_ring_oblivious_exploration_0`
(genuinely open).  Without a model: scattering (`ssync_randomized`), pattern-sequences,
universal-pattern-formation, uniform-circle-formation, dynamic-exploration (no Proofs, model
exists but no dynamic LCM engine, `Graphs/AgentsRound.lean`).  `pattern_formation`
(`opaque_oblivious_compass`) has a model but the obstruction (ASYNC opaque oblivious robots)
needs the pattern as a well-formed instance field and a for-all-schedules goal.

## Generator / assembler changes that unlock the most rows

1. In `generate_claims`, for records marked "impossible" with a team threshold in the survey
   (dispersion k >= 5, leader election n >= 2, scattering n >= 2), emit `Needs agents b` (team
   lower bound) instead of `Question M finite ...`; as written, the Question is always false
   whenever a one-agent solver exists (all of the models above).  This alone is the common
   blocker of ~10 of the 15 candidate rows.
2. Matter assembler: add a view-radius axis, require well-formed targets in `admits`, and read
   the goal as "for every schedule" (guarantee reading), so symmetry impossibilities can be
   stated.
3. Models for uniform-circle-formation, scattering, pattern-sequences, universal-pattern-formation.

## Question rows: audit 24 Oct

**The defect.**  `scripts/formalize.py` wrote every record the survey marks *impossible* as
`Question M finite finite finite finite` ("no algorithm meets the goal in every instance it
admits") and kept the survey's preconditions as comments.  In the models of the library the
team is the algorithm's measure (an algorithm admits the instances of its own team), so such
a row is **false** as soon as a team outside the precondition has a solver (one agent is
always dispersed, one particle always scattered or elected), and **too strong** when the
survey states the impossibility for one team only.

**The shape added** (`MobilityMatters/Formalization/Framework.lean`):

```lean
def QuestionOn (M : Model) (P : M.World → Prop) (a c b t : Bound M.World) : Prop :=
  ¬ ∃ alg, bounds a c b t alg ∧ (∃ w, M.admits alg w ∧ P w) ∧
      ∀ w, M.admits alg w → P w → M.Solves alg w
```

* *Not trivially false*: the clause `∃ w, admits alg w ∧ P w` keeps only the algorithms for
  the class, so the one-agent solver (which admits no instance with `k ≥ 5`) cannot refute it.
* *Not trivially true*: a class no algorithm admits makes it true (`QuestionOn.of_not_inhabited`),
  so a proof counts only with `QuestionOn.Inhabited` and a non-degenerate model;
  `QuestionOn.Met` (the goal is met in an admitted instance of the class) is the strong
  witness, not required, because some impossibilities make the whole class unsolvable
  (two adjacent particles under a weak scheduler).
* *Agreement with `Question`*: `QuestionOn.question` (if every algorithm admits an instance of
  the class, `QuestionOn` implies `Question`: this is why the class-A rows below whose
  precondition restricts the instances are faithful consequences), `Question.questionOn_true`.
* *Sanity*: `teamModel` (a trivial solver for the team of one): `teamModel_not_question`,
  `teamModel_questionOn`, `teamModel_questionOn_met`.

**The generator**: an explicit table `QUESTION_ON` in `scripts/formalize.py`, keyed by
(family, variant, `lb_<j>` / `optimal_<measure>`), value = the Lean predicate (over the generic
fields of `Model`), the quoted survey words and the reason.  No free text is parsed; the
generator refuses an entry whose row is not a plain `Question`, and an entry that matches no
record.

**Classes.**  A = `Question` is faithful in the model (the preconditions are axes or
assumptions of the variant, or restrict the instances in a way every algorithm of the model
admits); B = a precondition on the team that the axes do not fix: restated as `QuestionOn`;
C = a precondition on the algorithm, the view, the goal, or another variant, which the model
must carry: recorded, statement unchanged.  **A 31, B 6, C 16** (53 rows, 36 variants).

| row(s) | class | reason | action |
|---|---|---|---|
| black-hole-search `async_ring`: `lb_Dobrev2007Ring_async_ring_2` | A | "if $n$ is unknown ... deterministic": the paper model has one uniform algorithm for all rings | none; PROVED (`lb_unknown_n_async_ring`) |
| dispersion `dynamic`: `optimal_memory_dynamic`, `optimal_time_dynamic` | B | the lower bounds' precondition "$k \ge 5$"; the team axis `k-le-n` admits one agent, which disperses (`assemble_dispersion_one_agent_solver`), so `Question` was false | **`QuestionOn (5 ≤ team)`**; C remains: the engine is static (`1-interval` recorded, not assembled) |
| exploration-luminous `ring_oblivious_async_stop`: `optimal_colours_…` | A | "$1 \le k < n$": every algorithm admits rings larger than its team | none; PROVED |
| exploration-luminous `grid_async_perpetual_chirality`: `lb_Bramas2026AsyncGrid_…_0`, `optimal_agents_…`, `optimal_colours_…` | C | "robots may never share a node (the model of the paper)": the model has `exclusivity := towers`, and the variant's own open question asks whether towers make the task solvable | record: the assembler must set exclusivity for this variant |
| exploration-luminous open questions: `ring_fsync_stop`, `ring_async_perpetual`, `grid_async_perpetual_chirality`, `…_chirality_phi2`, `grid_async_perpetual_phi2` (2), `…_phi3`, `torus_fsync_perpetual`, `…_phi2`, `triangular_fsync_perpetual` (10 rows) | A | open questions: the measures they ask about are in the bounds; no precondition is dropped (the bounds of `grid_async_perpetual_chirality`'s question come from the text's terminating result, not from the question) | none (`ring_async_perpetual` answered and torus `phi2` refuted in library models, as recorded) |
| exploration-recolourable `recolourable_cactus`: `open_…_0` | A | open question; family not touched (standing rule) | none |
| exploration `stop`: `lb_Dieudonne2012Tokens_stop_0`, `_1`, `optimal_memory_stop`, `optimal_time_stop` | A | "deterministic agent, no upper bound on $n$, no marking": uniform program, no knowledge, no marking in the axes | none; PROVED (`StopImpossible`) |
| gathering-graphs `anonymous`: `lb_Dieudonne2016Anonymous_anonymous_0` | C | "gathering with detection by a universal algorithm when no bound on $n$ is known": detection is not a goal of the model and a per-team algorithm is not universal; a team threshold would make it hold through symmetric unsolvable starts that the survey's problem excludes | record |
| gathering `no_multiplicity` (3), `two_ssync` (2) | A | "deterministic oblivious, no multiplicity detection, $n \ge 2$, SSYNC, non-rigid, no common frame" / "$n = 2$, oblivious": axes, team `three-plus` / `two` | none; PROVED (`Bridge`) |
| gathering `homonymous`: `lb_Asahiro2025MAS_homonymous_0` | A | "with one identifier": the model fixes `ids := homonymous 1` | none; PROVED (SUB-FAMILY, as recorded) |
| gathering `limited_compass`: `lb_Flocchini2005Limited_limited_compass_0` | A | "if the initial distance graph is disconnected": every algorithm (team ≥ 2) admits disconnected starts, and the proof uses one (`startLC`) | none; PROVED |
| gathering `limited_one_axis`: `open_…_0` | A | open question (two robots, in the bounds) | none |
| gathering `two_lights_crash` (3) | A | "SSYNC; full lights, rigid moves, common coordinate system": axes, team `two`, crash budget | none (no model) |
| gathering `crash`: `lb_Pattanayak2019Crash_crash_0` | C | "if the capabilities are relaxed further": a weaker model than the variant's, whose best result solves the task | record (no model) |
| gathering `byzantine_ssync`: `optimal_colours_byzantine_ssync` | B | "$n = 3$, $f = 1$ (Theorem 4.4)": team axis `three-plus`, the survey records three robots only | **`QuestionOn (team = 3)`**; C remains: the Byzantine fault is not in the recorded assumptions (no model; `Variants.Gathering.ByzantineSsync.no_gathering_three_one` is the theorem to bridge) |
| hybrid-shape-formation `planar`: `lb_Gmyr2020Tile_planar_1` | C | a sub-task (finding a safely removable tile, finite automaton, no pebble), "rules out the naive approach, not shape formation": the variant's own result contradicts the row | record |
| leader-election-amoebots `silbot_holes`: `optimal_time_silbot_holes` | C | "Impossible in plain SILBOT; with exterior awareness $O(n^2)$": exterior awareness is a capability of the algorithm (the variant's result uses it); the lower bound itself is text-only (qualifier); no team in the survey | record |
| leader-election-amoebots `stationary_chirality`: `lb_Bazzi2019Stationary_stationary_chirality_0` | B | "$k$-fold symmetry: fewer than $k$ leaders", "for example between two particles"; one particle elects itself | **`QuestionOn (team = 2)`**; C remains: existential goal (`MatterGoal.holds`), shape condition in the goal and not in `admits` |
| leader-election-amoebots `stationary_direction`: `lb_Chalopin2026Stationary_…_0` | C | "explicit termination impossible ... implicit termination remains possible": the model's goal is implicit | record |
| oblivious-exploration `ring`: `open_ring_oblivious_exploration_0` | A | open question (four robots, in the bounds) | none |
| pattern-formation `opaque_oblivious_compass` (3) | C | Theorem 1 of [Bose2021Opaque] is witnessed at $n = 3k+2$, $k \ge 2$, which the survey does not record; the plain row (every team ≥ 2) claims more and can be met through ill-formed patterns or coincident starts | record (faithful form: `QuestionOn` on `team = 3k+2`, once the survey records it, with well-formed patterns) |
| pattern-sequences `lights_async`: `lb_Das2020Luminous_lights_async_1` | A | Theorem 2's condition (1) (a pattern with more points than robots) exists for every team | none (no model) |
| ring-deployment `oriented`: `lb_Flocchini2008Deployment_oriented_0` | C | "exact deployment without orientation": the unoriented ring, another setting | record (`…_not_stated` in `RingDeployment/Proofs.lean`, unchanged) |
| scattering-amoebots `silbot`: `lb_Navarra2025Scattering_silbot_0`, `optimal_time_silbot` | B | "three particles in a row"; one particle is always scattered | **`QuestionOn (team = 3)`**; C remains: the 1-hop view ("open with the 2-hop view of SILBOT"), existential goal, and `axes_silbot`'s defaults `connected` + `stationary` make the row hold in `model_silbot` by an artefact (no `Met` witness there) |
| scattering `ssync_randomized`: `lb_Dieudonne2009Scatter_ssync_randomized_0` | C | "deterministic algorithms": the variant is randomized and its results solve the task | record (no model) |
| shape-formation-amoebots `silbot_chirality` (2) | C | "a symmetric initial configuration": targets are unconstrained in the model (true by artefact); the witness, three particles, is the paper's (Fig. 2b of [Navarra2023Line]), not the survey's | record |
| uniform-circle-formation `async`: `lb_Flocchini2017Uniform_async_0` | A | "if two robots start at the same point": every team ≥ 2 has such starts | none (no model) |
| universal-pattern-formation `sequential`: `lb_Flocchini2026Universal_sequential_0` | C | "under FSYNC": another scheduler; the variant's own result solves the task | record (no model) |

**Non-emptiness, checked** (a scratch file, not part of the library): the classes are
inhabited in the three generated models that exist -- `model_dynamic` (five agents, one per
node of the ring of five nodes, a well-formed instance of the variant, with the idle
program of five agents), `model_silbot` (three particles) and `model_stationary_chirality`
(two particles) -- so no corrected row is true for the empty-class reason; the axioms are
`propext`, `Classical.choice`, `Quot.sound`.

**No regression**: none of the six changed rows is referenced by a Lean proof (checked by
name); the rows proved over the old shape (`stop` ×4, `no_multiplicity` ×3, `two_ssync` ×2,
`homonymous`, `limited_compass`, `async_ring`, `ring_oblivious_async_stop`, the ring/torus
open rows) are class A and unchanged.  The status rows of the six are updated
(`dispersion.md`, `gathering.md`, `scattering-amoebots.md`, `leader-election-amoebots.md`):
STATED ONLY, statement corrected.

**Follow-ups (not done here).**
1. The sibling per-instance rows `∀ alg w, (restr) → ¬ M.Solves alg w` that `impossible_prop`
   builds from a parsed restriction claim failure on *every* instance of the class, which is
   stronger than the survey: `lb_Kshemkalyani2020Dynamic_dynamic_0/1` (false: five agents on a
   dispersed start), `lb_Agmon2006Fault_byzantine_ssync_0` and `optimal_time_byzantine_ssync`
   (`n = 3` read as `M.size w = 3`, the number of distinct points in the plane model), and the
   rows of `no_compass`, `disoriented`, `byzantine` (leader election / partitioning) and
   `ring_exclusive_perpetual_1`.  Those that are per-instance true and proved
   (`two_ssync_0`, `ring_oblivious_async_stop`) must stay; the others can move to `QuestionOn`
   through the same table.
2. The optimality records marked *impossible* are generated without the preconditions of the
   variant's lower bounds (`impossible_prop(meas, [], note)`), so a variant whose lower bound
   is text-only still gets a plain `Question` (`silbot_holes`).
3. Assembler fixes for the C rows: exclusivity for `grid_async_perpetual_chirality`; a view
   radius, a for-all-schedules goal, the shape condition in `admits`, and scattering-specific
   `connectivity`/`movement` defaults for the matter models; dynamic graphs in the
   GraphAgents engine; well-formed patterns in the plane models.
4. `scripts/rank_obligations.py` keys the status by obligation name across families, and names
   collide (`obligation_optimal_time_silbot` is in coating-amoebots and scattering-amoebots):
   the `claim` count moved by one for that reason only.

## Needs rows: audit 24 Oct

**The defect.**  A survey lower bound "at least `b` robots / colours", or an impossibility under a
precondition ("`k ≥ 5`", "`n = 3`"), was generated **per instance**: `Needs M μ b`
(`∀ alg w, admits → μ < b → ¬ Solves`), `∀ alg w, μ alg < f w → ¬ Solves`, `NeedsOmegaEach`, or
`∀ alg w, (restriction) → ¬ Solves` (from `impossible_prop`).  That says every algorithm fails in
*every* instance of the class, which is false as soon as one instance is solved (an algorithm
written for it; the ring of two nodes; two robots that start gathered).  The survey's claim is
uniform: no algorithm within the bound meets the goal in every instance it admits (the adversary
chooses the instance).  Two further misreadings were found on the way: `M.size w = 3` / `= 2`
(distinct points of the start in the plane models) where the survey means three / two robots
(`M.team`), and `1 < M.agents alg` in k-grouping, where the survey's `k` is the number of groups.
The `Needs` docstring said "fails in every instance it admits" while meaning the uniform reading;
it now says what the definition says.

**Shapes** (`MobilityMatters/Formalization/Framework.lean`).  Reused `QuestionOn` (class `P`, the
bound in the slot of its measure; the guard `∃ w, admits alg w ∧ P w` keeps it from being
trivially false; an empty class makes it true, so a proof counts only with `QuestionOn.Inhabited`
and a non-degenerate model).  New lemmas: `QuestionOn.of_each` (per instance ⇒ uniform),
`QuestionOn.of_never_solves`, `Needs.questionOn_agents`, `Needs.questionOn_colours`; sanity model
`degenerateModel` (`degenerateModel_uniform`: the uniform bound holds; `_not_perInstance`: the
per-instance one is false; `_met`).  **One new shape**, `NeedsOmegaOften` (Ω on infinitely many
instances, for a measure that does not depend on the instance: "`Ω(log n)` robots for infinitely
many `n`"), needed because `NeedsOmegaEach` (every instance) is false there and `NeedsOmega` on a
constant measure collapses to "no algorithm solves everything"; it carries its own non-emptiness
guard (an algorithm below the bound is admitted on each witness); sanity: `needModel_needsOmegaOften`
(satisfiable), `NeedsOmegaOften.not_of_solves_everywhere` and `linearModel_not_needsOmegaOften`
(fails where a bounded solver exists).  The BHS `Δ + 1` / `Δ + 2` rows use
`∃ d₀, ∀ d ≥ d₀, QuestionOn (degree ≤ d) (agents ≤ d [+ 1])` (no new shape).  All new theorems:
axioms `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`, scratch file).

**Generator.**  Two explicit tables in `scripts/formalize.py`, `PER_INSTANCE_OK` (kept, with a note)
and `PER_INSTANCE_UNIFORM` (restated, or `None` = text only), keyed like `QUESTION_ON`; each entry
quotes the generated proposition it replaces (`was`; the generator refuses a mismatch and an unused
entry), the survey's record and the reason.  No free text is parsed.

**Counts.**  106 rows audited (every generated obligation of a per-instance or `Needs` form, plus the
four worst-case rows that ignored `admits`): **F 9** (kept per instance: BHS single agent ×4,
decontamination hypercube, dynamic-exploration one agent, ring-oblivious-async-stop ×2, gathering
two-ssync), **U 89** (79 → `QuestionOn`, 2 → `∃ d₀ …QuestionOn`, 2 → `NeedsOmegaOften`, 4 →
admitted worst case, 2 → text only: Ilcinkas `Ω(n/log n)·opt` and Feletti "trivial: one colour"),
**8 not audited** (exploration-recolourable, standing rule).  Obligations: 1076 → **1074**.

**PROVED rows that were unfaithful as generated** (they proved the stronger per-instance statement,
true only in the sub-family / library model used, and that implies the corrected statement, now
proved in the same model; statuses unchanged, status rows say so): exploration-luminous
`lb_Ooshita2022Ring_ring_fsync_perpetual_0`, `…_async_perpetual_0` (SUB-FAMILY, `PaperRing`, and
VACUOUS in `ObligationsRing`), `…_fsync_perpetual_1`, `lb_Bramas2023Chirality_grid_fsync_stop_0`
(VACUOUS); oblivious-exploration `lb_Devismes2013Probabilistic_ring_0`, `…_ring_ssync_0`,
`lb_Lamani2010Ring_ring_1`, `…_ring_ssync_1`, `lb_Flocchini2013Ring_ring_3`, `…_ring_ssync_3`
(SUB-FAMILY; also the `_generated_vacuous` ones of `Bridge.lean`), `lb_Blin2010Exclusive_…_0`, `…_1`
(VACUOUS); black-hole-search `lb_Dobrev2006Searching_async_whiteboards_0` (VACUOUS, per class in
`paperClassModel`).  The per-instance theorems are kept under `_perInstance` / `_perClass` names.
**New discharge**: `lb_Ooshita2022Ring_ring_fsync_stop_0` (PROVED (VACUOUS),
`ObligationsRing.lb_agents_ring_fsync_stop_uniform_vacuous`).

**Files changed**: `Formalization/Framework.lean`, `scripts/formalize.py` (→ `Claims.lean`),
`Formalization/ObligationsRing.lean`, `Survey/ExplorationLuminous/{PaperRing,Proofs}.lean`,
`Survey/ObliviousExploration/{Proofs,Bridge}.lean`, `Survey/BlackHoleSearch/Proofs.lean`,
`Survey/Decontamination/Proofs.lean` (docstring), `scripts/rank_obligations.py` (status keyed by
(family, name); variants keyed by family; a `QuestionOn` with a bound counts as a lower bound),
`verify/ranking.md`, the status files of black-hole-search, decontamination, dispersion,
exploration, exploration-luminous (incl. the triage counts: x 39 → 2, b 10 → 46, v 2 → 3),
gathering, k-grouping, leader-election-plane, mutual-visibility, oblivious-exploration,
uniform-circle-formation.  Not edited: `verify/survey/STATUS.md` (its total 1076 is now 1074).

**Status of the work (stopped at the coordinator's request, consistent state).**  Done: the audit,
the tables, the regeneration (`generate_models.py --check` clean), the re-proofs, the status rows,
the ranking.  Builds: touched targets green; whole-library `lake build` green at 07:27 (9282 jobs;
a first attempt failed only on a missing `Survey/Patrolling.olean`, a race with a concurrent build;
only markdown changed after).  **Open**: (1) the C-blockers the uniform statements do not remove
(lights robots with `K` states and knowledge of `n`, plane algorithms written for their own team so
"`n` unknown" is not expressible, no Byzantine fault in the recorded assumptions, k-grouping needs
the number of groups in its model, dynamic graphs in the GraphAgents engine); (2) non-emptiness
witnesses (`QuestionOn.Inhabited`) were not written per generated model (trivially true for the
class `True` whenever a model has an admitted instance; not checked model by model); (3)
`AgentComplexityIs` / `ColourComplexityIs` have no guard (an algorithm that admits nothing is a
vacuous solver) and quantify over all teams -- not audited; (4) the `\text{opt}` misreading of
`harmless_remainder` may affect results (`Claim`s) too -- not audited; (5) the per-instance rows of
exploration-recolourable are unchanged (standing rule); (6) uncertain verdicts: BHS `dynamic-ring`
(per instance on rings `n > 3` per the paper; restated uniformly to be safe), k-grouping (`QuestionOn`
on every instance is true only if the family's model restricts to `1 < k`, groups of ≥ 2 robots),
the colour-row teams read from the preconditions (`exact 2`, `exact 3`, `≤ 4` for Datta).

### The audit table

| family | rows | generated form | F/U | reason | statement now |
|---|---|---|---|---|---|
| black-hole-search | `lb_Dobrev2006Searching_async_whiteboards_0` | `∀ alg w, … → ¬ Solves` | U | Theorem 3.4 of [Dobrev2006Searching] is a worst case over the graphs of maximum degree at most `Δ` (`3 ≤ Δ ≤ n - 4`), the adversary choosing the graph; per graph the reading is false, since a protocol written for one graph (its map) locates the black hole w… | `∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → QuestionOn (fun w => M.degree w ≤ d) (Bound.atMost (fun _ => d))` |
| black-hole-search | `lb_Dobrev2007Ring_async_ring_0`, `lb_Dobrev2006Searching_async_sod_0`, `lb_Dobrev2006Searching_async_map_0`, `lb_Dobrev2006Searching_tokens_map_0` | `Needs` agents | F | the survey's bound is per instance: on every simple 2-connected graph (three nodes or more) a single agent either never enters an unexplored node, and then cannot tell two candidate nodes apart, or the adversary puts the black hole on the first node it ente… | unchanged |
| black-hole-search | `lb_Balamohan2016Tokens_tokens_0` | `∀ alg w, … → ¬ Solves` | U | Theorem 1 of [Balamohan2016Tokens] lets the adversary choose one of three graphs, for every large enough `Δ` ("for large enough Δ the adversary can force also these last two agents to enter the black hole"); per graph the reading is false, since a protocol … | `∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → QuestionOn (fun w => M.degree w ≤ d) (Bound.atMost (fun _ => d + 1))` |
| black-hole-search | `lb_DiLuna2025DynamicBHS_dynamic_ring_0` | `Needs` agents | U | Theorem 2 of [DiLuna2025DynamicBHS] is for the rings of more than three nodes; the per-instance reading claims the bound on every ring, the small ones included, and on a ring whose only non-home nodes are two a survivor locates the black hole by elimination | `QuestionOn True (agents ≤ 2)` |
| decontamination | `lb_Flocchini2008Hypercubes_hypercube_0` | `NeedsOmegaEach` | F | the bound is the connected monotone search number of the hypercube, a property of each hypercube: every connected monotone strategy for it, even one written for it, needs that many agents ([Flocchini2008Hypercubes]) | unchanged |
| decontamination | `lb_Ilcinkas2009Monotonicity_unknown_monotone_0` | `NeedsOmegaEach` | U | the bound is a competitive ratio to the optimum `opt` of the graph (the survey writes `Ω(n/log n)·opt`; the generator dropped `·opt`), for strategies that do not know the graph and whose number of agents depends on it; the measure `agents` of the Framework … | no proposition (text only) |
| dispersion | `lb_Kshemkalyani2020Dynamic_dynamic_0`, `lb_Kshemkalyani2020Dynamic_dynamic_1` | `∀ alg w, … → ¬ Solves` | U | the per-instance reading is false: five agents that start on five distinct nodes are dispersed at once; the impossibility of [Kshemkalyani2020Dynamic] (Theorem 1) is the adversary's choice of the start and of the graph sequence, for every team of at least f… | `QuestionOn (fun w => 5 ≤ M.team w)` |
| dynamic-exploration | `lb_DiLuna2020Dynamic_ring_0` | `Needs` agents | F | the survey's bound is per instance: on every ring the adversary removes the edge over which the single agent wants to leave its node, so it never leaves it (Observation 1 and Corollary 1 of [DiLuna2020Dynamic]) | unchanged |
| exploration-luminous | `lb_Ooshita2022Ring_ring_fsync_perpetual_0`, `lb_Nagahama2023Ring_ring_async_perpetual_phi2_0` | `Needs` agents | U | one robot explores the ring of two nodes (both of its directions lead to the other node), and the instances of the variant include it, so the per-instance reading is false; the survey's bound is the variant's: no algorithm with fewer robots explores every r… | `QuestionOn True (agents ≤ 1)` |
| exploration-luminous | `lb_Ooshita2022Ring_ring_fsync_perpetual_1`, `lb_Nagahama2023Ring_ring_async_perpetual_phi2_1`, `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_1`, `lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_1`, `lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_1`, `lb_Das2025Triangular_triangular_fsync_perpetual_1` | `Needs` colours | U | the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is sta… | `QuestionOn True (= 2) (colours ≤ 1)` |
| exploration-luminous | `lb_Ooshita2022Ring_ring_fsync_stop_0`, `lb_Nagahama2023Ring_ring_async_stop_phi2_0` | `Needs` agents | U | the adversary chooses the ring (the robots cannot tell a small ring from a large one before they stop), and on a ring of at most as many nodes as robots a start that covers every node is explored at once, so the per-instance reading is false; the survey's b… | `QuestionOn True (agents ≤ 2)` |
| exploration-luminous | `lb_Datta2013Local_ring_fsync_stop_1` | `Needs` colours | U | the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is sta… | `QuestionOn True (≤ 4) (colours ≤ 1)` |
| exploration-luminous | `lb_Ooshita2022Ring_ring_async_perpetual_0` | `Needs` agents | U | the adversary activates the robots and chooses the ring ("two robots, any number of colours, n ≥ 6"), and on the ring of two nodes two robots that start on both nodes explore it perpetually by standing still, so the per-instance reading is false; the survey… | `QuestionOn True (agents ≤ 2)` |
| exploration-luminous | `lb_Ooshita2022Ring_ring_async_stop_0` | `Needs` agents | U | the adversary chooses the ring (the robots cannot tell a small ring from a large one before they stop), and on a ring of at most as many nodes as robots a start that covers every node is explored at once, so the per-instance reading is false; the survey's b… | `QuestionOn True (agents ≤ 3)` |
| exploration-luminous | `lb_Datta2013Local_ring_oblivious_fsync_stop_0` | `Needs` agents | U | the adversary chooses the ring (the robots cannot tell a small ring from a large one before they stop), and on a ring of at most as many nodes as robots a start that covers every node is explored at once, so the per-instance reading is false; the survey's b… | `QuestionOn True (agents ≤ 4)` |
| exploration-luminous | `lb_Datta2013Local_ring_oblivious_async_stop_0` | `∀ alg w, … → ¬ Solves` | F | the survey's impossibility is per instance: for every ring of `n > 1` nodes and every team of `k < n` oblivious robots, terminating exploration fails ([Datta2013Local], Theorem 3.1, Corollary 3.2; the optimality: "For every $k < n$"); proved per instance in… | unchanged |
| exploration-luminous | `optimal_agents_ring_oblivious_async_stop` | `∀ alg w, … → ¬ Solves` | F | as the lower bound of the variant: the impossibility is per instance, "For every $k < n$"; was proved per instance in the generated model; **withdrawn 12 Nov 2026** (defect queue item 32: the proof rested on the engine's reading of termination; the row reads STATED ONLY) | unchanged |
| exploration-luminous | `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_0`, `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_phi2_0`, `lb_Bramas2023Chirality_grid_async_perpetual_chirality_phi2_0`, `lb_Bramas2023Chirality_grid_fsync_stop_chirality_0`, `lb_Bramas2023Chirality_grid_fsync_stop_0`, `lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_0`, `lb_Bramas2023Chirality_grid_fsync_stop_phi2_0`, `lb_Bramas2023Chirality_grid_async_stop_chirality_phi2_0`, `lb_Bramas2023Chirality_grid_async_stop_phi2_0` | `Needs` agents | U | a single robot on the grid of one node (or on a grid of two nodes) meets the goal, and the instances of the variant include it, so the per-instance reading is false; the survey's bound is the variant's | `QuestionOn True (agents ≤ 1)` |
| exploration-luminous | `lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1`, `lb_Bramas2023Chirality_grid_fsync_stop_chirality_1` | `Needs` colours | U | the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is sta… | `QuestionOn True (= 2) (colours ≤ 2)` |
| exploration-luminous | `lb_Rauch2021Chirality_grid_fsync_perpetual_0`, `lb_Nagahama2022Grid_grid_async_stop_chirality_0`, `lb_Nagahama2022Grid_grid_async_stop_0` | `Needs` agents | U | the argument is the adversary's choice of a large enough grid ("on a large enough grid", "grids of at least 9 × 9 nodes"), and two robots meet the goal on the grid of one or two nodes, so the per-instance reading is false; the survey's bound is the variant's | `QuestionOn True (agents ≤ 2)` |
| exploration-luminous | `lb_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1`, `lb_Bramas2026AsyncGrid_grid_async_perpetual_phi2_1`, `lb_Darwich2023Torus_torus_fsync_perpetual_chirality_1`, `lb_Darwich2023Torus_torus_fsync_perpetual_1`, `lb_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1` | `Needs` colours | U | the survey's colour bound is for the team of its precondition, not for every team (the variant's other results use more robots and fewer colours), and the adversary chooses the instance, so the per-instance reading over every team is false; the bound is sta… | `QuestionOn True (= 3) (colours ≤ 1)` |
| exploration-luminous | `lb_Rauch2021Chirality_grid_async_perpetual_phi2_0`, `lb_Rauch2021Chirality_grid_async_perpetual_phi3_0` | `Needs` agents | U | the argument is the adversary's choice of a large enough grid ("on a large enough grid", "grids of at least 9 × 9 nodes"), and two robots meet the goal on the grid of one or two nodes, so the per-instance reading is false; the survey's bound is the variant'… | `QuestionOn True (agents ≤ 2)` |
| exploration-luminous | `lb_Darwich2023Torus_torus_fsync_perpetual_chirality_0`, `lb_Darwich2023Torus_torus_fsync_perpetual_0`, `lb_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_0`, `lb_Darwich2023Torus_torus_fsync_perpetual_phi2_0` | `Needs` agents | U | the adversary chooses the torus ("two robots that travel together follow an integer vector, which fails on tori whose sides are multiples of its components"), so the per-instance reading is false (a pair of robots explores the tori whose sides are coprime t… | `QuestionOn True (agents ≤ 2)` |
| exploration-luminous | `lb_Das2025Triangular_triangular_fsync_perpetual_0`, `lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0` | `Needs` agents | U | a robot far from the border is moved back and forth by the adversary, which needs a large enough grid; a single robot meets the goal on a grid of one or two nodes, so the per-instance reading is false; the survey's bound is the variant's | `QuestionOn True (agents ≤ 1)` |
| exploration-recolourable | `lb_Hiraoka2026Block_recolourable_0`, `lb_Hiraoka2026Block_recolourable_cactus_0`, `lb_Hiraoka2026Block_recolourable_trees_0`, `lb_Bockenhauer2023Inports_once_0`, `lb_Bockenhauer2023Inports_once_known_n_0`, `lb_Bockenhauer2023Inports_once_trees_0`, `lb_Cohen2008Label_label_guided_0`, `lb_Cohen2008Label_label_guided_oblivious_0` | (family excluded) | — | not audited (standing rule) | unchanged |
| exploration | `lb_Diks2004Tree_trees_perpetual_0`, `lb_Czyzowicz2012Periodic_designer_ports_0` | worst case, no `admits` | U | the statement is the worst-case reading (some instance needs the bound), as the survey's, but its hypothesis "meets the goal in every instance" ranges over the instances the algorithm does not admit (ill-formed ones, S11) and its witness need not be admitte… | worst case over admitted instances, with `∃ w, admits` |
| exploration | `optimal_memory_trees_perpetual`, `optimal_time_designer_ports` | `Claim ∧` worst case, no `admits` | U | the statement is the worst-case reading (some instance needs the bound), as the survey's, but its hypothesis "meets the goal in every instance" ranges over the instances the algorithm does not admit (ill-formed ones, S11) and its witness need not be admitte… | worst case over admitted instances, with `∃ w, admits` |
| gathering | `lb_Flocchini2016Constant_two_ssync_0` | `∀ alg w, … → ¬ Solves` | F | the survey's impossibility is per instance: two oblivious robots at two distinct points never gather under SSYNC, whatever the start ([Suzuki1999Formation], Theorem 3.1; the variant fixes the team at two, so `M.size w = 2` -- two distinct points -- is the c… | unchanged |
| gathering | `lb_Agmon2006Fault_byzantine_ssync_0`, `optimal_time_byzantine_ssync` | `∀ alg w, … → ¬ Solves` | U | `M.size` counts the distinct points of the start (`Assemble/Plane.lean`), while the survey's `n = 3` is three robots (the team axis is `three-plus`); and the per-instance reading is false, since three robots that start at one point are gathered; the impossi… | `QuestionOn (fun w => M.team w = 3)` |
| gathering | `lb_Viglietta2013Rendezvous_two_lights_0`, `lb_Prencipe2007Impossibility_lights_ssync_0`, `lb_Prencipe2007Impossibility_lights_async_0`, `lb_Terai2023Gathering_fcom_sequential_0` | `Needs` colours | U | the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant | `QuestionOn True (any team) (colours ≤ 1)` |
| gathering | `lb_Otaka2026TwoState_two_fcom_ssync_0`, `lb_Otaka2026TwoState_two_fcom_0`, `lb_Otaka2026TwoState_two_fcom_rigid_0`, `lb_Otaka2026TwoState_two_fsta_0`, `lb_Otaka2026TwoState_two_fsta_rigid_0`, `lb_Otaka2026TwoState_two_fsta_async_0` | `Needs` colours | U | the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant | `QuestionOn True (any team) (colours ≤ 2)` |
| gathering | `lb_Okumura2023External_two_fcom_ssync_1` | `Needs` colours | U | the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant; the precondition "colour-only (class L) algorithms" is a precondition… | `QuestionOn True (any team) (colours ≤ 2)` |
| gathering | `lb_Otaka2026TwoState_fcom_ssync_0` | `Needs` colours | U | the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant; the precondition "without seeing the robots at its own point" is a pr… | `QuestionOn True (any team) (colours ≤ 2)` |
| gathering | `lb_Otaka2026TwoState_fsta_ssync_0` | `Needs` colours | U | the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant ("without restrictions on the start") | `QuestionOn True (any team) (colours ≤ 2)` |
| k-grouping | `lb_Efrima2009Partition_no_compass_0`, `optimal_time_no_compass` | `∀ alg w, … → ¬ Solves` | U | the survey's `k` is the number of groups (a parameter of the instance, `Survey/KGrouping/Goal.lean`), not the number of robots, which the generator read as `M.agents`; and the per-instance reading is false (a start without symmetry is split into groups); th… | `QuestionOn (fun _ => True)` |
| leader-election-plane | `lb_Dieudonne2013Geoleader_disoriented_0` | `∀ alg w, … → ¬ Solves` | U | `M.size` counts the distinct points of the start (`Assemble/Plane.lean`), while the survey's `n = 2` is two robots: three robots on two points include starts that are not symmetric; the impossibility is stated on the class of the teams of two | `QuestionOn (fun w => M.team w = 2)` |
| mutual-visibility | `lb_DiLuna2017Mutual_lights_0`, `lb_DiLuna2017Mutual_lights_ssync_nonrigid_0`, `lb_DiLuna2017Mutual_lights_async_time_0`, `lb_DiLuna2017Mutual_lights_async_one_axis_0`, `lb_Alsaedi2022Fat_fat_fsync_0`, `lb_DiLuna2017Mutual_crash_one_axis_0` | `Needs` colours | U | the per-instance reading is false: a start in which every robot already sees every other one is solved at once; the survey's bound is that no algorithm with one colour solves every start; the precondition "$n$ is unknown" is a precondition on the algorithm,… | `QuestionOn True (any team) (colours ≤ 1)` |
| mutual-visibility | `lb_Aljohani2018Faults_byzantine_0`, `optimal_colours_byzantine`, `optimal_time_byzantine` | `∀ alg w, … → ¬ Solves` | U | `M.size` counts the distinct points of the start, while the survey's `n = 3` is three robots; and the per-instance reading is false, since three robots that start in general position already see each other; the impossibility of [Aljohani2018Faults] is state… | `QuestionOn (fun w => M.team w = 3)` |
| oblivious-exploration | `lb_Devismes2013Probabilistic_ring_0`, `lb_Devismes2013Probabilistic_ring_ssync_0`, `lb_Devismes2013Probabilistic_ring_randomized_ssync_0` | `Needs` agents | U | on a ring of at most as many nodes as robots a start that covers every node is explored at once ("every $n > k$"), so the per-instance reading is false; the survey's bound is the variant's | `QuestionOn True (agents ≤ 3)` |
| oblivious-exploration | `lb_Lamani2010Ring_ring_1`, `lb_Lamani2010Ring_ring_ssync_1` | `Needs` agents | U | the bound of [Lamani2010Ring] (Lemma 1) is for the even rings, from a start with two axes of symmetry; four robots explore the odd rings (the variant's result), so the per-instance reading is false; the survey's bound is the variant's | `QuestionOn True (agents ≤ 4)` |
| oblivious-exploration | `lb_Flocchini2013Ring_ring_3`, `lb_Flocchini2013Ring_ring_ssync_3` | `NeedsOmegaEach` | U | the survey's bound holds "for infinitely many $n$" (the rings of `lcm(1, …, m)` nodes, [Flocchini2013Ring], Theorem 4.1); the per-instance reading on every ring is false (seventeen robots explore every prime ring of more than seventeen nodes); the faithful … | `NeedsOmegaOften` |
| oblivious-exploration | `lb_Blin2010Exclusive_ring_exclusive_perpetual_0` | `Needs` agents | U | "$n \ge 3$": a single robot that moves back and forth explores the ring of two nodes perpetually and exclusively, so the per-instance reading is false; the survey's bound is the variant's | `QuestionOn True (agents ≤ 2)` |
| oblivious-exploration | `lb_Blin2010Exclusive_ring_exclusive_perpetual_1` | `∀ alg w, … → ¬ Solves` | U | the impossibilities of [Blin2010Exclusive] for three robots on the rings of fewer than ten nodes are from specific starts ("$n = 3, 6, 9$ are referred to the $k \mid n$ case", the evenly spaced start; "from specific symmetric starts"), so the per-instance r… | `QuestionOn (fun w => M.size w < 10) (Bound.exact 3)` |
| oblivious-exploration | `lb_Devismes2012Grid_grid_0` | `Needs` agents | U | two robots at the two ends of the grid of three nodes in a row explore it (they meet in the middle and stop), so the per-instance reading is false; the survey's bound ("grids with at least 3 nodes") is the adversary's choice of the start and the grid | `QuestionOn True (agents ≤ 2)` |
| uniform-circle-formation | `lb_Feletti2024Optimal_opaque_lights_1` | `NeedsOmegaEach` | U | the survey records a counting triviality ("trivial: at least one colour"), not an impossibility; as a per-instance statement it says that an algorithm without a light fails everywhere, which is false of oblivious robots on a start that is already a uniform … | no proposition (text only) |

