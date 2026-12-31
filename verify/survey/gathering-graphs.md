# Gathering in graphs (`gathering-graphs`): the status of the obligations

Family: "Gathering in graphs" (`data/problems/gathering-graphs.json` in the
survey's data), model `mobile-agents-on-graphs`.  Five variants: `anonymous`,
`labelled`, `homonymous`, `weak-byzantine`, `byzantine`.  The two measures of the
family are **time** (rounds until the agents meet) and **team** (the number of
good agents needed when `f` agents are Byzantine).

**The goals and the measures are formalised**, once, in
`MobilityMatters/Survey/GatheringGraphs/Goal.lean`:

* the goals: `Gathers` (all the good agents are at the same node in some round),
  `GathersWithDetection` (they are, and each of them declares it),
  `TerminatingGathers` (they stay gathered on one node) and
  `TerminatingGathersWithDetection` (they stay, and they declare) -- all four on
  top of `MobilityMatters/Common/Goals.lean` and `MobilityMatters/Common/Round.lean`,
  and all four reusing the spec predicate `MobilityMatters.Specs.GathersInGraph`
  (the one tagged `-- problem: gathering-graphs`);
* the measures: the **time** (`GatherTime`, `DetectionTime`, `StopGatherTime`,
  built on `MobilityMatters.Goals.FirstTime`) and the **team**
  (`MobilityMatters.Survey.GatheringGraphs.Team.goodCount`, with
  `Team.withFaulty` for a team with `f` Byzantine agents);
* the sanity lemmas: each goal is met on the trivial instance (one node, all the
  agents on it) and in the toy execution of `Common/Round.lean`, and each goal
  fails on the symmetric configuration of two agents on two different nodes, so no
  goal is vacuous; and the inclusions between the goals are proved (detection
  implies plain gathering, termination implies both).

**Every variant now has a model.**  The five assembled models
`model_<variant>` are in `MobilityMatters/Survey/GatheringGraphs/Models.lean`,
and each of them is checked to carry the assumptions the survey records for its
variant (`model_<variant>_assumptions`).  The **obligations** of the family are
discharged -- or left stated -- in
`MobilityMatters/Survey/GatheringGraphs/Proofs.lean`.

**Status line.**

* `PROVED` -- the obligation is proved over a model of its variant in which **some
  algorithm meets the goal in every instance**: the proof is not vacuous.
* `PROVED (VACUOUS)` -- the obligation is proved over the model of its variant, but
  only because **no** algorithm meets the goal in every instance of that model (see
  below); the proof says nothing about the survey's claim.
* `PROVED (WEAKENED)` -- the generated obligation is proved, and the generated
  statement is **weaker** than the survey's claim (the bounds the survey records
  could not be read off by the generator, so the obligation leaves the measure
  unconstrained).
* `NEGATION PROVED` -- the question is answered, in the negative: no algorithm
  with the measures of the survey meets the goal.  **No row of this family carries
  this status**: the claims that are false in the model are false for a reason that
  comes from the *shape* of the model, and such a refutation is not a result.
* `DISCHARGED (trivially)` -- the generated obligation is the **placeholder** `True`
  (the question names no measure the model can state): it is discharged as it is
  generated, and the survey's question itself is not settled.
* `STATED ONLY` -- the obligation is stated in `Claims.lean` over the survey's
  interface (`Formalization.Model`) and over the model of its variant, and nothing
  more is claimed about it: the model cannot settle it.  A refutation that comes
  from the *shape* of a model is not a result, and the rows of the results of the
  papers are of this kind.
* `PROVED (PAPER MODEL, text-only bound)` -- the survey's bound is recorded by the
  generator as **text only** (no proposition: it mentions the fault budget `f`, which the
  model's interface does not have); the paper's theorem is proved in the paper's own model
  (`MobilityMatters/Papers/GatheringModel.lean`) and re-exported in `Proofs.lean`.  It is
  not a discharge of a generated obligation.  (The companion word `PROVED (SUB-FAMILY: …)`
  of `verify/survey/oblivious-exploration.md` §1.2 is not used in this family: no
  generated obligation is addressed by a formalised theorem of the papers.)
* `PENDING model` -- the obligation cannot even be stated until the model of its
  variant exists; in `Claims.lean` the open questions are placeholders (`True`).

## The state of the family, and why the assembled model says so little

Three facts about the **assembled** model of the family
(`MobilityMatters.Assemble.GraphAgents.assemble`) decide every obligation of the
family, and all three are proved in
`MobilityMatters/Survey/GatheringGraphs/Proofs.lean`:

1. **The model measures no time.**  `M.time alg w = 0` for every algorithm and
   every instance (`model_<variant>_time`), so the model says nothing at all about
   the time bounds of the survey -- `poly(n)`, `O(n^3)`, `poly(n, log λ)`.
2. **The model's "detection" is free.**  The declaration of an agent is read from
   the **output channel** of the algorithm, which may always answer "yes": the
   goal `GathersWithDetection` of the model is the goal `Gathers` with an extra
   hypothesis that the algorithm can satisfy for free.  The survey's detection --
   the agents *know* that the gathering is complete, which for anonymous agents
   needs a bound on `n` ([Dieudonne2016Anonymous]) -- is therefore **not expressed**
   by the model.
3. **The model does not tie the number of good agents to the fault budget.**  The
   number of good agents of an instance is `w.goodCount`, which `InstanceOk` does
   not constrain, while the number of agents that may misbehave is the *variant's*
   budget `f` (`axes.crashes`).  The survey's **team** measure -- `f + 2` good
   agents against `f` weakly Byzantine ones, `f + 1` against `f` strongly
   Byzantine ones -- is therefore not a measure of the model, and the generator
   left the bound on the number of agents unconstrained.
4. **(Repaired by S1, 22 Oct 2026.)**  The executions the model ranged over were
   *ordinary* executions, so the Byzantine variants had no Byzantine agent
   (`execOk_faults_of_ordinary`, withdrawn).  The model now ranges over relaxed
   runs in which up to `f` agents, never good ones, deviate (`ExecOk`,
   `ExecOk_good_follows`).

And a fifth fact, the one that decides the shape of every obligation:

5. **(Repaired by S11, 22 Oct 2026.)**  The model used to admit the instances that
   are **not well formed for the axes** (the degenerate one, two nodes and no edge),
   so no algorithm met the goal in every instance it admitted; `InstanceOk` is now
   in `admits`.  What remains is the content: the two-node path defeats every algorithm of the team of two: the two agents
   cannot be told apart, and the two-node path cannot be told apart either
   (`no_gathering_twoNodePath`, `no_algorithm_meets_anonymous`,
   `no_algorithm_meets_homonymous`).  The consequence:
   * the `Claim`-shaped obligations of the **anonymous** and **homonymous** variants
     are *not* settled: the former shape refutations (`model_anonymous_no_claim`,
     `model_homonymous_no_claim`) rested on the degenerate instance, which the model
     no longer admits since S11 (22 Oct 2026, `InstanceOk` in `admits`); they were
     withdrawn, and the rows are `STATED ONLY`;
   * the claims of the **labelled** and **Byzantine** variants are *not* settled:
     the agents may read their own label, so the obstruction does not apply to them,
     and their rows stay `STATED ONLY`;
   * the `refuted_obligation_...` theorems and the `..._vacuous` discharge have been
     **withdrawn**: a refutation that comes from the shape of the model is not a
     result, and a vacuous discharge is a statement about the shape of the model
     rather than about the measure.

## The content: the symmetry obstruction

The file proves the impossibility the survey itself records for the variant
"Anonymous agents" -- *symmetric configurations of identical agents never gather*
([Dieudonne2016Anonymous]; the survey's own "Symmetric configurations of identical
agents"), over the model:

* the two agents of a team **cannot be told apart by their identifier**: the `ids`
  axis of the assembler is a *constraint on the instance* (`Ids.admits`), the program
  of the model is the same for every agent, its initial memory is the same, and the
  label of an agent is never read.  On a symmetric instance their **views** coincide
  as well -- the two agents are at mirror-image nodes, with the same memory and the
  same private state -- so they compute the same thing;
* the **two-node path** with one agent at each end is a **well-formed instance** of
  every variant of the family (`twoNodePath_instanceOk_<variant>`): a dispersed
  start on a connected graph.  Its swap of the two nodes is a symmetry of the
  port-labelled graph, without a fixed point;
* a round of the Look-Compute-Move engine **preserves** the symmetry of a
  configuration, so in the fully synchronous run the two agents are at mirror-image
  nodes in every round, and they **never meet** (`no_gathering_twoNodePath`,
  `no_algorithm_meets_<variant>`).

The two agents of the two-node path *cross* on its edge -- they swap in every
round.  The model counts a meeting **at a node** only, and so does the survey
-- "all agents must be at the same node at the same time"
([Dieudonne2016Anonymous], §1) -- so the reading of the model is the survey's own.

**Fidelity.**  The obstruction is *stronger* than the survey's claim in one
respect and *weaker* in another.  It is stronger in that it holds for the variants
the survey records with `ids = unique` as well: in the model the agents cannot be
told apart, so even the labelled variants are subject to it -- the survey's
labelled algorithms may read their own label, and the model has no such
capability, so the survey's labelled results are **not** refuted.  It is weaker in
that the model's goal is *gathering*, which the survey asks of the **gatherable**
configurations only: [Dieudonne2016Anonymous] characterises them, and the two-node
path with one agent at each end is not one of them.

## The obligations

| obligation | the Lean name | the paper | the goal it is about | status |
|---|---|---|---|---|
| Gathering of anonymous agents, in time polynomial in the size of the graph | -- (withdrawn by hub task 265; no declaration) | [Dieudonne2016Anonymous] | `Gathers` (the algorithm gathers every gatherable configuration) | NOT STATED — 23 Nov 2026 (hub task 265, Lean 2ca386fe; accepted 25 Nov 2026): RESULT_NOT_STATED. The survey row merges Thm 3.1 (PDF p.6: bound N, detection, class G, time poly(N)) and Thm 4.2 (PDF p.30: no bound, no detection, poly(n)); both hold only on gatherable configurations. The model has no class G, bound N, detection, meeting exchange or wake-on-visit, and the removed bound-free claim over every admitted instance was false (symmetric two-node start, `no_algorithm_meets_anonymous`) |
| No universal algorithm gathers anonymous agents *with detection* when no bound on the size of the graph is known | -- (withdrawn by hub task 265; no declaration) | [Dieudonne2016Anonymous] | `GathersWithDetection` (a lower bound: the goal cannot always be met) | NOT STATED — 23 Nov 2026 (hub task 265, Lean 2ca386fe; accepted 25 Nov 2026): Thm 4.1 (PDF p.16) negates a universal *detecting* solver on the gatherable class; the generic `QuestionT` negated plain meeting on every admitted instance, a different statement made true by symmetric starts. The engine's `.stop` declaration is free (no ban on an early false flag), so Thm 4.2's algorithm would meet it |
| Gathering of labelled agents, with no communication at all | -- (withdrawn by hub task 265; no declaration) | [Bouchard2023Chatter] | `Gathers` | NOT STATED — 23 Nov 2026 (hub task 265, Lean 2ca386fe; accepted 25 Nov 2026): Thm 4.1 (PDF p.47) is for dormant agents with adversarial wake-up and gathering with declaration. The variant's axis `start := .delay` is ignored by the engine (`Start/Delay.lean` only clears the round-0 guard; `Timing/Sync.lean` forces FSYNC) and the model has no detection or halting, so a statement would be weaker than the source and misreport delayed starts (label magnitudes are no obstruction: a program can recode l ↦ l+1) |
| Gathering with detection of more than `n/2` labelled agents, when `n` is known, in `O(n³)` rounds | -- (withdrawn by hub task 265; no declaration) | [Molla2023Fast] | `GathersWithDetection` (with the time measure `DetectionTime`) | NOT STATED — 23 Nov 2026 (hub task 265, Lean 2ca386fe; accepted 25 Nov 2026): Thm 16(i) (PDF p.16) needs known n, message exchange, all robots awake, IDs in [1, n^b], detection and k ≥ ⌊n/2⌋+1; the model gives no n, no exchange, dispersed starts only and no density guard |
| Gathering of homonymous agents, in time polynomial in `n` and in the length of the labels | -- (withdrawn by hub task 265; no declaration) | [Devismes2026Homonymous] | `Gathers` | NOT STATED — 23 Nov 2026 (hub task 265, Lean 2ca386fe; accepted 25 Nov 2026): Thm 4.1 (p.37) needs the advice K = binary representation of ⌈log log(µ+1)⌉ (size O(log log log µ), µ the multiplicity index), the symmetry-index-1 class of Thm 3.1 (p.10) and declaration; λ cannot be measured under `labelSpace .team`. Survey correction queued (builds/survey-data-batch-23nov.md) |
| Theorem 3.10 (`n` unknown, `f + 2` good agents, time polynomial in `n` and the label length) and Theorem 3.6 (`n` known, any number of good agents, time `4 n^4 P`) for `f + 2` good agents gather against `f` weakly Byzantine agents, when the size of the graph is unknown | `Claims.gathering_graphs.obligation_Dieudonne2014Mischief_weak_byzantine_0` | [Dieudonne2014Mischief] | `TerminatingGathersWithDetection`, with the team measure `Team.goodCount` | PROVED (`RowsByzantineBudget.obligation_Dieudonne2014Mischief_weak_byzantine_0`) — hub tasks 7067 and 7072, 7075, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: over the fault-budget families of `FaultBudgetWakeModels.lean` (dormant agents, bounded registers), one algorithm for each `f`; the goal does not ask that the common declaration is the first one, and the versions that ask it are proved too (`FaultBudget/`: `dieudonne36_strictTime`, `dieudonne310_strictTime`). Earlier, on the generated model without a budget: STATED ONLY — FALSE AT MODEL (`RowsWeakByzantine.not_claim`), hub task 6087: the model admits a single good agent; the source asks for at least f + 2, so it is not contradicted. Earlier: STATED ONLY -- Theorem 3.10 (*Weak-Byz-Unknown-Size*) is NOT STATED in the paper file. Model: local communication since hub #100 (was `communication = none`). |
| Theorem 4.5 (`n` known, `2f + 1`) and Theorem 4.6 (`n` unknown, `4f + 2`): `2f + 1` good agents gather against `f` strongly Byzantine agents (introductory bound) | `Claims.gathering_graphs.obligation_Dieudonne2014Mischief_byzantine_0` | [Dieudonne2014Mischief] | `TerminatingGathersWithDetection`, with the team measure `Team.goodCount` | PROVED (`RowsByzantineBudget.obligation_Dieudonne2014Mischief_byzantine_0`) — hub tasks 7067 and 7073, 7074, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: over the fault-budget families of `FaultBudgetWakeModels.lean` (dormant agents, bounded registers), one algorithm for each `f`; the goal does not ask that the common declaration is the first one, and the versions that ask it are proved too (`FaultBudget/`: `dieudonne45_strict`, `dieudonne46_strict`). Earlier, on the generated model without a budget: STATED ONLY — FALSE AT MODEL (`RowsByzantine.not_claim`), hub task 6086: the model admits a single good agent; the source is not contradicted. Earlier: STATED ONLY -- Theorems 4.5, 4.6 (the `2f + 1` / `4f + 2` algorithms) are NOT STATED in the paper file. Model: local communication since hub #100 (was `communication = none`). |
| Theorem 3.3 (`n` known, `f + 1`) and Theorem 4.3 (`n` unknown, `f + 2`): `f + 1` good agents gather against `f` strongly Byzantine agents (best bound) | `Claims.gathering_graphs.obligation_Bouchard2016Byzantine_byzantine_1` | [Bouchard2016Byzantine] | `TerminatingGathersWithDetection`, with the team measure `Team.goodCount` | PROVED (`RowsByzantineBudget.obligation_Bouchard2016Byzantine_byzantine_1`) — hub tasks 7067 and 7073, 7074, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: over the fault-budget families of `FaultBudgetWakeModels.lean` (dormant agents, bounded registers), one algorithm for each `f`; the goal does not ask that the common declaration is the first one, and the versions that ask it are proved too (`FaultBudget/`: `bouchard33_strict`, `bouchard43_strict`). Earlier, on the generated model without a budget: STATED ONLY — FALSE AT MODEL (`RowsByzantine.not_claim`), hub task 6086: the model admits a single good agent; the source is not contradicted. Earlier: STATED ONLY -- Theorem 3.3 (*Byz-Known-Size*) is NOT STATED in the paper file; only the matching lower bound (Theorem 3.2) is proved, see below. Model: local communication since hub #100 (was `communication = none`). |
| Theorem 4.1: polynomial-time gathering of strongly Byzantine agents by strong teams (at least `5 f^2 + 6 f + 2` good agents) with the advice `⌈log log N⌉` | `Claims.gathering_graphs.obligation_Bouchard2022Polynomial_byzantine_2` | [Bouchard2022Polynomial] | `TerminatingGathersWithDetection` | PROVED (`Row.obligation_Bouchard2022Polynomial_byzantine_2`) — hub task 7168, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: proved with our repaired version of Algorithm GATHER (`StrongTeam/Design.lean`), not with the printed algorithm; weaker than the source because the common declaration need not be the first one (`Row.bouchard41Strict` has it) and the programs know the port bound and see arrival ports. Earlier: STATED ONLY — restated 25 Dec 2026 over `StrongTeamRows.model_strongTeam` (hub task 7124: shared starts, one algorithm for all `f`, `N` a bound on the size). Earlier, on the generated model without a budget: false (`RowsByzantine.not_claim`), hub task 6086: the model admits a single good agent; the source is not contradicted. |
| Theorem 3.11 (`n` unknown): `f + 1` good agents cannot gather against `f` weakly Byzantine agents (lower bound `f + 2`) | `Claims.gathering_graphs.obligation_lb_Dieudonne2014Mischief_weak_byzantine_0` | [Dieudonne2014Mischief] | `TerminatingGathersWithDetection` and the simultaneous stop, with the team measure `Team.goodCount` | PROVED (`RowsByzantineTeam.obligation_lb_Dieudonne2014Mischief_weak_byzantine_0`) — hub tasks 7122, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: over the fault-budget families of `FaultBudgetWakeModels.lean`, one algorithm for each `f`; `stop` asks that the good agents declare for the first time in one common round, as the source does (p. 1:3); without it the weakly Byzantine statement is false at `f = 1` (`FaultBudget.WeakLower.not_goodQuestionOn_FwU`). |
| Theorem 4.7 (`n` known, `f ≥ 2`): `f` good agents cannot gather against `f` strongly Byzantine agents (lower bound `f + 1`) | `Claims.gathering_graphs.obligation_lb_Dieudonne2014Mischief_byzantine_0` | [Dieudonne2014Mischief] | `TerminatingGathersWithDetection`, with the team measure `Team.goodCount` | PROVED (`RowsByzantineTeam.obligation_lb_Dieudonne2014Mischief_byzantine_0`) — hub tasks 7123, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: for `f ≥ 2` only (at `f = 1` one good agent stops at once); over `FaultBudgetModels.FsK`, all agents awake from round 0, which is the stronger statement. |
| Theorem 3.11 (`n` unknown): `f + 1` good agents cannot gather against `f` strongly Byzantine agents (lower bound `f + 2`) | `Claims.gathering_graphs.obligation_lb_Dieudonne2014Mischief_byzantine_1` | [Dieudonne2014Mischief] | `TerminatingGathersWithDetection` and the simultaneous stop, with the team measure `Team.goodCount` | PROVED (`RowsByzantineTeam.obligation_lb_Dieudonne2014Mischief_byzantine_1`) — hub tasks 7122, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: over the fault-budget families of `FaultBudgetWakeModels.lean`, one algorithm for each `f`; `stop` asks that the good agents declare for the first time in one common round, as the source does (p. 1:3); without it the weakly Byzantine statement is false at `f = 1` (`FaultBudget.WeakLower.not_goodQuestionOn_FwU`). |
| The team of weakly Byzantine gathering is tight: `f + 2` good agents for unknown `n`, `1` for known `n` | `Claims.gathering_graphs.obligation_optimal_team_weak_byzantine` | [Dieudonne2014Mischief] | `TerminatingGathersWithDetection` and the simultaneous stop, with the team measure `Team.goodCount` | PROVED (`RowsByzantineTeam.obligation_optimal_team_weak_byzantine`) — hub tasks 7122, 7075 and 7072, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: over the fault-budget families of `FaultBudgetWakeModels.lean`, one algorithm for each `f`; `stop` asks that the good agents declare for the first time in one common round, as the source does (p. 1:3); without it the weakly Byzantine statement is false at `f = 1` (`FaultBudget.WeakLower.not_goodQuestionOn_FwU`). The survey's sentence on [Hirose2025SelfStabilizing] is the row `lb_Hirose2025SelfStabilizing_weak_byzantine_1`. |
| The team of strongly Byzantine gathering is tight: `f + 1` good agents for known `n` (lower half for `f ≥ 2`), `f + 2` for unknown `n` | `Claims.gathering_graphs.obligation_optimal_team_byzantine` | [Dieudonne2014Mischief], [Bouchard2016Byzantine] | `TerminatingGathersWithDetection` and the simultaneous stop, with the team measure `Team.goodCount` | PROVED (`RowsByzantineTeam.obligation_optimal_team_byzantine`) — hub tasks 7122, 7123, 7073 and 7074, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: over the fault-budget families of `FaultBudgetWakeModels.lean`, one algorithm for each `f`; `stop` asks that the good agents declare for the first time in one common round, as the source does (p. 1:3); without it the weakly Byzantine statement is false at `f = 1` (`FaultBudget.WeakLower.not_goodQuestionOn_FwU`). |
| Open question: gathering without communication when no bound on the size of the graph is known | -- (withdrawn by hub task 265) | [Bouchard2023Chatter] | `Gathers` | OPEN, NOT STATED — 23 Nov 2026 (hub task 265, Lean 2ca386fe, OPEN_NOT_STATED; accepted 25 Nov 2026): as worded the question is answered by [Bouchard2023Chatter] Thm 4.1 (PDF p.47); the paper's own open problem (Conclusion, PDF p.49) is polynomial-time gathering with no prior knowledge. The placeholder `True` and its trivial discharge in `Proofs.lean` are deleted |
| Open question: polynomial-time Byzantine gathering with teams of size close to `f + 1` | `Claims.gathering_graphs.open_byzantine_gathering_graphs_0` | [Bouchard2016Byzantine] | `TerminatingGathersWithDetection` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True`; the survey's question is not settled) |
| No universal algorithm for self-stabilizing gathering against weakly Byzantine agents without knowledge (lower bound, "impossible") | `Claims.gathering_graphs.obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1` | [Hirose2025SelfStabilizing] | `QuestionT M finite finite finite finite` (no program meets the goal in every admitted instance, of every team) | PROVED — 6 Nov 2026 (`HiroseImpossibility.obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1`, `Survey/GatheringGraphs/HiroseImpossibility.lean`): the generated uniform `QuestionT` over the generated model `model_weak_byzantine`, by the paper's own argument (Theorem 3.1, Cases 1 and 2) on oriented rings: a good agent that may be the only good one (`goodCount = 1`, the other agent weakly Byzantine and keeping away from it) runs its solo run, which is the same on every oriented ring, and the goal makes it stop within `T` rounds (`solo_eventually_still`, `solo_bounded`); two good agents `T₀ + T₁ + 1` nodes apart on the ring of `2(T₀ + T₁) + 3` nodes then never meet (`apart`, `no_program_gathers`). The proof uses neither the detection conjunct of the goal, nor the finiteness of the memory, nor the communication between co-located agents (the agents of the runs are never co-located). Non-vacuity: `HiroseImpossibility.obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1_met` (`QuestionOnT.Met`: the stay-and-declare program `stayProgram` meets the goal on every admitted instance with one good agent, `stay_solves`, e.g. the admitted ring `wA 0`). The model's goal (terminating gathering, from `termination = stop`) is the goal of the paper's Theorem 3.1 (GAT: the good agents stop at one node); the self-stabilizing *perpetual* gathering is the open question below. Since hub task #100 (25 Nov 2026) the model has local communication ([Dieudonne2014Mischief] §1.2, [Hirose2025SelfStabilizing] §2.1; `GRAPH_SOURCE_AXES`): every program is admitted, not only silent ones, so the statement is stronger; the proof is unchanged. Axioms: `propext`, `Classical.choice`, `Quot.sound` |
| Open question: self-stabilizing perpetual gathering of weakly Byzantine agents with no global knowledge | `Claims.gathering_graphs.open_weak_byzantine_gathering_graphs_0` | [Hirose2025SelfStabilizing] | -- | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (`Proofs.open_weak_byzantine_gathering_graphs_0`, 5 Nov 2026; the generated obligation is the placeholder `True`; the survey's question is not settled) |

## The rows that stay open, and a model artefact (5 Nov 2026)

*(25 Nov 2026: historical. The anonymous, homonymous and labelled declarations named below were withdrawn by hub task 265 and are NOT STATED; see the obligations table.)*

**The one-agent artefact (pitfall (a), reported, not exploited).**  `graphTask` forces the team
of a *rendezvous* algorithm to `2`, but puts no constraint on the team of a *gathering*
algorithm, and the model admits an algorithm on the well-formed instances of its own team.  So
the program of **one** agent that stays forever, with an output channel that always declares,
meets the goal of every variant of the family in every instance it admits: one good agent is
always gathered (`GatheredIn`), and under `termination = stop` it stays and declares.  The
witness is not empty (one-agent instances are well formed: one node, or any connected graph with
one agent).  Checked in a scratch file, **not** in the library, for `model_anonymous`
(`Claim model_anonymous finite finite finite finite` by the one-agent "stay" program, exit 0,
5 Nov 2026).  Consequences:

* every generated `Claim` of the family (`Dieudonne2016Anonymous_anonymous_0`,
  `Bouchard2023Chatter_labelled_0`, `Devismes2026Homonymous_homonymous_0`,
  `Dieudonne2014Mischief_weak_byzantine_0`, `Dieudonne2014Mischief_byzantine_0`,
  `Bouchard2016Byzantine_byzantine_1`, `Bouchard2022Polynomial_byzantine_2`; very likely
  `Molla2023Fast_labelled_1` too, whose `O(n³)` time the stay program meets with time `0` --
  only the `anonymous` row was checked in Lean) has a degenerate proof; none is recorded, the rows stay `STATED ONLY`;
* the two `Question` rows (`lb_Dieudonne2016Anonymous_anonymous_0`,
  `lb_Hirose2025SelfStabilizing_weak_byzantine_1`) are **false** in the model for the same
  reason; they stay `STATED ONLY`, and no refutation is recorded.

**The assembler change** (not done here: `Assemble/GraphAgents.lean` is shared by every family
on graphs).  Either (i) add the conjunct `(goal.family = .gatheringGraphs → 2 ≤ w.team)` to
`graphTask`, as `team = 2` is there for rendezvous -- this changes the arity of `graphTask`, so
every anonymous-constructor proof of a `graphTask` in the library (e.g.
`LabelledTrees.wfm_solves`) needs one more component; or (ii) a value `atLeastTwo` of the `team`
axis (`TeamOk := 2 ≤ k`), set as the family default of `gathering-graphs` in
`scripts/generate_models.py`, which touches only the models of this family and needs no change
to the proofs of the others.  (ii) is the isolated one.

**After that change, the rows are still open**, for the reason of the labelled rendezvous rows
(`verify/survey/rendezvous.md`, "The rows that stay open"): the topology of every variant is
`arbitrary`, the model's programs have a fixed finite number of states and do not know `n`, and
the survey's algorithms use memory growing with `n` and the labels; the labels of the model are
`{0, …, team - 1}`, so `λ`, `L` are constants.  A gathering algorithm of the model would have to
bring finite automata together in every graph, which the literature on finite automata
([Fraigniaud2005Automaton]; Rollik 1980) points against.  The anonymous and homonymous rows
also admit the symmetric starts the survey excludes (`no_algorithm_meets_anonymous`).  The
fix is the one of the rendezvous family: unbounded memory, unbounded labels, and an `admits`
restricted to gatherable configurations.  Fact 1 of the list above ("the model measures no
time") predates the time measure of 4 Nov 2026 (`instanceTime`, `Model.timeBounded`).

## What is discharged, exactly

| survey obligation | Lean declaration | status |
|---|---|---|
| the results of the **anonymous** and **homonymous** variants | -- | **NOT STATED since hub task 265** (23 Nov 2026): no faithful statement over the model; before, `STATED ONLY` after the shape refutations were withdrawn with S11 |
| `obligation_lb_Dieudonne2016Anonymous_anonymous_0` (the survey records the variant "Anonymous agents" as **impossible** for gathering *with detection* when no bound on `n` is known) | -- | **NOT STATED since hub task 265** (23 Nov 2026); before, not discharged: the `..._vacuous` discharge rested on the shape of the model and was withdrawn |
| the open question of `byzantine` | `open_byzantine_gathering_graphs_0` | the generated obligation is a placeholder (`True`); the row is marked `DISCHARGED (trivially)`. The open question of `labelled` (`open_labelled_gathering_graphs_0`) is NOT STATED since hub task 265 |

The **content** of the file is the symmetry obstruction: `no_gathering_twoNodePath`
and its five instances `no_algorithm_meets_<variant>`.  It is the survey's own
bottleneck for the variant "Anonymous agents" -- *symmetry* -- and it is what the
model says about the gathering of two agents that cannot be told apart.

## The papers, in the paper's model (22 Oct 2026)

`Proofs.lean`, section `PaperModels`, reads the paper files
`MobilityMatters/Papers/Dieudonne2014Mischief.lean`, `Bouchard2016Byzantine.lean` and
`Dieudonne2016Anonymous.lean`, proved in the faithful gathering model
`MobilityMatters/Papers/GatheringModel.lean` (labels read by the agent, starts and
wake-up times of the adversary, dormant agents woken by visitors, exchange of information
between co-located agents, strongly Byzantine agents within the budget `f`, termination as a
halting state of the program).

| survey statement | Lean declaration | status |
|---|---|---|
| text-only lower bound of the variant "Byzantine agents": team at least `f + 1` ([Dieudonne2014Mischief] Theorem 4.7, "holds even in a ring of known size") | `lb_team_byzantine_f` (exactly `f` good agents), `lb_team_byzantine_atLeast` (at least `k` good agents, `2 ≤ k ≤ f`; [Bouchard2016Byzantine] Theorem 3.2) | **PROVED (PAPER MODEL, text-only bound)** for `f ≥ 2`, on the oriented ring of `2f` (resp. `2k`) nodes, every program (any memory type, even knowing the ring). `f = 1` is not covered (the paper's proof needs two good agents). The goal is satisfiable in the model (`GatheringModel.haltAtOnce_gathers`), but the matching algorithm for `f + 1` good agents ([Bouchard2016Byzantine] Theorem 3.3) is not formalised, so the bound's tightness is not witnessed |
| text-only lower bound `f + 2` (size unknown; [Dieudonne2014Mischief] Theorem 3.11) | -- | NOT STATED in the paper file (the cluster networks are not formalised) |
| survey summary of "Anonymous agents": "which configurations of identical agents can gather is characterised" | `anonymous_gatherable_only_if` ([Dieudonne2016Anonymous] Theorem 3.1, "only if") | proved in the paper's model; not an obligation; the "if" direction is NOT STATED |

**Why not the generated models** (what blocks a bridge, for these theorems and for the
algorithms when they are formalised):

1. **Start policy (not a blocker; S5, 22 Oct 2026).**  The assembled model starts the agents
   where the *instance* says (`GraphAgentInstance.start`, `initialConf_is_the_instance_start`):
   the adversary chooses the start, as in the papers, constrained by the `initial` axis.
2. **Faults (repaired by S1, 22 Oct 2026).**  The runs of the assembled model are now
   relaxed: up to `f` agents (never good ones) deviate from the program.  What remains is
   the bridge from the paper's Byzantine agents (which impersonate good ones in Theorem
   4.7) to the engine's relaxed runs, which is not formalised.
3. **Wake-up and exchange.**  The engine has no dormant agents woken by a visitor and no
   exchange of memories between co-located agents; the papers' runs need both.
4. **Team and budget.**  The team measure of the papers (good agents against the budget `f`)
   is not a measure of the model (item 3 of the list above), and the bound mentions `f`, so
   the generator states no proposition for it.
5. **Algorithms.**  Every generated `Claim` of the family needs a paper's algorithm with its
   correctness proof; none is formalised in the paper files (all NOT STATED).

## Two further points, for the reader of this file

* The optimality claims of the family (the *team* measure is tight, at `f + 1`
  resp. `f + 2`; the *time* measure is unknown) are **not** obligations in
  `Claims.gathering_graphs`: the generator states no proposition for them (the
  bounds mention `f`, a quantity the model's interface does not have).  They are
  therefore not rows of the table above; the *team* measure itself is formalised,
  as `Team.goodCount` and `Team.withFaulty_card`.
* The family has **no** perpetual goal: gathering is a one-shot task, and the
  agents stop once they have met ([Dieudonne2016Anonymous], §1: "We are interested
  only in terminating algorithms, in which every agent eventually stops forever").
  The four goals of `Goal.lean` are the four readings of *detection* and
  *termination* that the literature uses.

[Dieudonne2014Mischief]: https://doi.org/10.1145/2629656
[Dieudonne2016Anonymous]: https://doi.org/10.1007/s00453-015-9982-0
[Bouchard2016Byzantine]: https://doi.org/10.1007/s00446-016-0276-9
[Bouchard2022Polynomial]: https://doi.org/10.1007/s00446-022-00419-9
[Bouchard2023Chatter]: https://doi.org/10.1137/20M1362899
[Devismes2026Homonymous]: https://doi.org/10.1145/3798129.3800807
[Molla2023Fast]: https://doi.org/10.1109/IPDPS54959.2023.00015

## Generator switch (6 Nov 2026): the team comes from the instance

The models are now `Assemble.GraphAgentsTeam.assembleT` (`scripts/generate_models.py`, `GRAPH_AGENTS_TEAM_FAMILIES`): an algorithm is one index-free program, run by the team of the instance (`model_<variant>_teamAt`), admitted on every well-formed instance. The generated obligations are `ClaimT` and `QuestionT`
(`scripts/formalize.py`, `gathering_graphs_team_shape`). Team classes: every source is stated
for every team of its variant, so every row takes the class of all admitted teams
(`Bound.finite`); the impossibilities of [Dieudonne2016Anonymous] (Theorem 4.1) and
[Hirose2025SelfStabilizing] ("holds for every number of good agents") are the uniform
`QuestionT`. The Byzantine rows ([Dieudonne2014Mischief], [Bouchard2016Byzantine]) bound the
number of **good** agents (`f + 1`, `f + 2`, `2f + 1`), which is not the team of the model
(`w.goodCount` is not `M.team w`), so their class is not stated (a note in `Claims.lean`).
Every booked row keeps its status: the three placeholder rows stay DISCHARGED (trivially)
(`Proofs.open_*`, now discharged with `model_<variant>_assumptions`); every other row stays
STATED ONLY. The symmetry obstruction is kept for the fixed-team assembler
(`Proofs.no_algorithm_meets_anonymous_fixed`, `..._homonymous_fixed`) and transferred to the
generated models (`Proofs.no_algorithm_meets_anonymous`, `..._homonymous`, over
`assembleUniform`, with `model_<variant>_eq_uniform`).

**The one-agent artefact is gone.** The artefact of 5 Nov (above) used a program of *one*
agent, admitted only on the instances of its own team. A `ClaimT … Bound.finite` asks one
program for every admitted team, so the "stay" program no longer witnesses the claims, and
the two `Question` rows are no longer false for that reason. In the two anonymous variants
the two-node path (team two, admitted) now defeats every program
(`no_algorithm_meets_anonymous`), which would *refute* `ClaimT model_anonymous Bound.finite …`
and *prove* the `QuestionT` row `lb_Dieudonne2016Anonymous_anonymous_0`. Neither is booked:
the reason is the symmetric start, which the survey excludes (it asks for the gatherable
configurations only), so it is a fact about the model's instances and not the survey's
argument (Theorem 4.1 of the paper is about detection without a bound on `n`). The rows stay
STATED ONLY.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `open_byzantine_gathering_graphs_0` | `byzantine` | Polynomial-time Byzantine gathering with teams of size close to $f+1$. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_labelled_gathering_graphs_0` | `labelled` | Gathering without communication when no bound on $n$ is known. | OPEN, NOT STATED since hub task 265 (23 Nov 2026); was VACUOUS (placeholder True). |
| `open_weak_byzantine_gathering_graphs_0` | `weak-byzantine` | Can weakly Byzantine agents solve self-stabilizing perpetual gathering (from arbitrary memory states, all good agents eventually always at one node) with no global knowledge? [Hirose2025SelfStabilizing] solve it with upper bounds on $n$, $k$ and $f$ and the length of the largest label of a good agent, and leave this open. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Rows examined, 6 Nov 2026 (evening)

*(25 Nov 2026: historical. The anonymous, homonymous and labelled declarations named below were withdrawn by hub task 265 and are NOT STATED; see the obligations table.)*

Lane "gathering-graphs and rendezvous with the uniform toolkit".  The toolkit: rotor-router
dispersion, group DFS, crash rotor, CHOOSE-NEXT, and the engine's memory ceiling
(`UniformMemoryType.uniform_bits_le_type`: a uniform program has a constant number of states and
of data values plus one port register; the label is read-only).

**Proved.** `obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1` (see its row above):
`Survey/GatheringGraphs/HiroseImpossibility.lean`.

**A consequence, not booked.**  `obligation_Dieudonne2014Mischief_weak_byzantine_0` is
`ClaimT M finite finite finite finite` over the same model, i.e. literally the negation of the
Hirose row, so it is **false** in the model.  The reason is a shape reason: the source's
`f + 2` is a bound on the number of *good* agents (`n` unknown, `f` known), which the model
cannot state (the generator's note: "the class is not stated"), so the model asks the
algorithm to gather for every number of good agents -- Hirose's setting.  No refutation is
recorded; the row stays STATED ONLY.  The same argument works for strongly Byzantine agents
(a Byzantine agent may also keep away from the good one), so the three `ClaimT` rows of the
variant `byzantine` (`Dieudonne2014Mischief_byzantine_0`, `Bouchard2016Byzantine_byzantine_1`,
`Bouchard2022Polynomial_byzantine_2`) are false in the model for the same shape reason (their
sources bound the good agents by `f + 1`, `2f + 1`, or ask for large teams, and the first two
know `n`); not proved, not booked.

**25 Dec 2026 (hub task #7067).** The rows of [Dieudonne2014Mischief] and [Bouchard2016Byzantine] are
restated over families of models with a fault budget `f`, dormant agents and the good agents bounded as in
the sources, and are **PROVED** (`Survey/GatheringGraphs/Rows/ByzantineBudget.lean`). The lower bounds and the
tight teams (hub tasks #7122, #7123) are **PROVED** in `Rows/ByzantineTeam.lean`.
`Bouchard2022Polynomial_byzantine_2` is restated over strong teams (hub task #7124) and is
**PROVED** in `StrongTeam/Row.lean` (hub task #7168), by our repaired version of GATHER, not by the printed one.

**Examined and rejected** (each stays as booked above):

* `obligation_Dieudonne2016Anonymous_anonymous_0`, `obligation_Bouchard2023Chatter_labelled_0`,
  `obligation_Molla2023Fast_labelled_1`, `obligation_Devismes2026Homonymous_homonymous_0`
  (`ClaimT`, every admitted team, topology `arbitrary`, dispersed start, `communication = none`):
  a solver must make every team of `k ≥ 2` agents meet on **every** connected graph.  The
  agents of the engine are silent and have a constant memory plus one port register
  (`uniform_bits_le_type`); for `k = 2` this is rendezvous of two finite automata in arbitrary
  graphs, which needs the exploration of every graph by a finite automaton
  ([Fraigniaud2005Automaton]: no automaton with `K` states explores every graph of maximum
  degree 3).  None of the toolkit's programs applies: the rotor-router explores only through
  the rotors of *settled* agents (`k ≤ n` dispersion), group DFS needs a rooted start, and
  CHOOSE-NEXT explores trees and graphs of maximum degree 2 only.  The anonymous and homonymous
  rows are moreover false in the model on the symmetric two-node path (the survey asks for the
  gatherable starts only), and `Molla2023Fast` needs `n` known and `O(n³)` rounds.
* `obligation_lb_Dieudonne2016Anonymous_anonymous_0` (`QuestionT`): true in the model only on
  the symmetric two-node path (`no_algorithm_meets_anonymous`), a start the survey excludes;
  the source's Theorem 4.1 is about detection without a bound on `n`, and the model's goal of
  the variant (`termination = return`) has no detection at all.  A proof from the symmetric
  start would be a shape result; not booked.
* `obligation_Dieudonne2014Mischief_weak_byzantine_0` and the three `ClaimT` rows of `byzantine`:
  false in the model (above); a refutation from the shape of the model is not a result.
* The three placeholder rows (`open_*`): `True`, nothing to prove.

Counts (site builder `family_counts`): before, 0 proved, 3 vacuous, 10 stated; after, 1 proved,
3 vacuous, 9 stated.

## Rows examined, 6 Nov 2026 (night): with the engine's register

Lane "rendezvous and gathering-graphs with the register" (engine commit 2d14d64: a uniform
program may keep a natural number in its light, `usesReg`; the memory is measured by its size and
must be bounded over every round of every admitted run, `RegBoundedOn`).  The register removes
the finite-automaton obstruction of the evening item above: an agent can now run an enumerating
walk with backtracking (`Rendezvous/LabelledArbitrary.lean`, `wStep_reaches`, which discharged
seven rendezvous rows).  **No row of this family changes status.**  Examined and not done:

* `obligation_Bouchard2023Chatter_labelled_0` (`ClaimT`, time finite; variant `labelled`:
  unique labels from `{0, …, k-1}`, dispersed start, FSYNC, silent agents that see only the
  number of agents at their node, uniform program for every `k`, termination `return`).
  The rendezvous strategy (label `0` waits, the others walk and stop at the first agent they
  meet) does **not** gather `k ≥ 3` agents: two walkers, or a walker and a waiting agent's
  node, can meet away from the agent labelled `0`, and a silent agent cannot tell which agent it
  met.  A candidate algorithm, not formalised: label `0` never moves and keeps no clock (so the
  team of one has a bounded register), and answers every arrival at its node by stepping out
  through port `0` and back (a "knock"); the agents labelled `ℓ ≥ 1` walk one at a time in
  slots of a global schedule of epochs `E = 1, 2, …` (in epoch `E` the labels `1..E`, each
  running the walk phases `0..E`, every step padded to three rounds so that the slot lengths do
  not depend on the graph), wait two rounds at every occupied node, and stay for good exactly
  when the count drops and comes back (the agent `0` answered); the others never move outside
  their slot.  Its proof needs invariants over all `k` agents, the slot arithmetic and the knock
  protocol, far beyond this lane's budget.  Route recorded; row stays STATED ONLY.
* `obligation_Molla2023Fast_labelled_1` (`ClaimT` with time `O(n³)`, read on every admitted
  instance with a uniform time bound): the source needs `n` known (the variant's `knowledge` is
  `none`) and a polynomial exploration; the enumerating walk is exponential, and the candidate
  above has no polynomial bound.  Row stays STATED ONLY.
* The anonymous and homonymous `ClaimT` rows: unchanged (symmetric starts, as above).

Counts (site builder `family_counts`): 1 proved, 3 vacuous, 9 stated, before and after.

**12 Nov 2026 (defect queue item 40).**  The variants with `ids = unique` (`labelled`,
`weak-byzantine`, `byzantine`) take the label space `any`: the adversary picks distinct labels of
any size, not counted in memory ([Hirose2025SelfStabilizing]: "Each agent a ∈ A has a unique ID
a.id but knows only its own ID"; "Agents have unbounded memory"; `labelled`, `byzantine`:
provisional, the sources not read yet).  `lb_Hirose2025SelfStabilizing_weak_byzantine_1` stays
**PROVED** over the new model.

**25 Nov 2026 (hub task #100).** The Byzantine variants have `communication := .local` (sources
above). `lb_Hirose2025SelfStabilizing_weak_byzantine_1` stays **PROVED**, stronger;
`FaultBudgetModels.axes_weakU_one`/`axes_strongU_one` (rfl) replace `axes_*_one_none`.

## Pattanayak2026Rendezvous audit (hub task 2493, 8 Dec 2026)

| Variant | Row | Source and reading | Status |
|---|---|---|---|
| `labelled` | Result 2 | Remark 5.13 (p. 31). Gathering by following the smallest label requires state exchange at meetings. The model has silent programs and lacks the minimum-label reading needed for the time bound. | NOT STATED |
| `labelled` | `obligation_lb_Pattanayak2026Rendezvous_labelled_0` | Corollary 3.8 (p. 15). The hard instances have `k ≥ 2`, `n ≥ 6k` and simultaneous starts. `NeedsOmegaTimeEveryTeam M (fun w => M.size w ^ 4 / M.team w ^ 4) (fun _ => True)` uses one constant across team sizes. | PROVED (`RowsLabelled.obligation_lb_Pattanayak2026Rendezvous_labelled_0`) — hub task 6246, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY |
| `labelled` | `open_labelled_gathering_graphs_1` | Section 7, problem 5 (p. 34). How the minimum gathering time depends on team size. The cited `O(n^3)` upper bound assumes simultaneous starts, known `n` and polynomially bounded labels (p. 6). | TEXT ONLY (`True` placeholder) |
