# Treasure hunt: the obligations of the family

> **12 Nov 2026 — the hand-written draft `MobilityMatters/Survey/TreasureHunt.lean` is removed
> from the tree.**  It was committed once (91a99604, 23 Oct 2026) as an unfinished draft: it
> contained a `sorry` (`adviceAgent_run`), it did not compile (three errors in
> `nthPort_exists_of_PathLeads` and `adviceAgent_run`, against its own `nthPort_back`), it was
> never imported by `MobilityMatters.lean` or by any other module, and no declaration of it
> (`PortGraph`, `huntAgent`, `nthPort`, `model_finite` …, `stmt_obligation_*`) is used anywhere.
> The family's models are the generated ones (`Survey/TreasureHunt/Models.lean`, over
> `Assemble.GraphAgents`) and its obligations are re-applied in `Survey/TreasureHunt/Proofs.lean`;
> see "Current generated-obligation tracker" below, which is the status of record.  The two
> sections below that describe the draft ("Status" and "The model, in detail", and the
> `stmt_obligation_*` names of the first table) are **historical**: they describe the removed
> file.  No status changes (every row of the family is STATED ONLY or a placeholder).  The draft
> is in the history (`git show 91a99604:MobilityMatters/Survey/TreasureHunt.lean`); its one
> idea worth keeping — the hunting agent that enumerates port lists and walks back — is the
> enumerating walk `wStep` of `Survey/Rendezvous/LabelledArbitrary.lean`, proved there.

**Status.**  The family `treasure-hunt` (`data/problems/treasure-hunt.json`) now has
a **concrete model for each of its five variants**, in
`MobilityMatters/Survey/TreasureHunt.lean` (namespace
`MobilityMatters.Survey.TreasureHunt`).  The model of each variant is faithful to the
paper behind that variant: a **port-labelled graph** (ports numbered `0, 1, 2, …`,
possibly of infinite degree), the start node `s`, the treasure node `v*`, an
**agent** that is a deterministic program with unbounded memory reading the **view**
(the degree of the node, the port by which it entered it, and the label of the node in
the labelled variants), the goal of **reaching the treasure**, the **cost** as the
number of edge traversals, and the **help** as the number of bits of advice or of
pebbles.

The **six results** the survey records for the family are **stated** against these
models (`stmt_obligation_...`), and the survey's **three open questions** are
**discharged** (the survey states them as `True`, so they are discharged trivially --
see *Generator problems* below).  None of the six results is **proved**; the reasons
are given in the table and in the docstrings of the statements.  None of the three
questions is **answered**: the generated obligation is a placeholder, and the question
itself is still open.  The file `MobilityMatters/Survey/TreasureHunt/Proofs.lean` records
the **diagnosis** of the models: the five models of the family are **one model** (the
advice, the pebbles, the node labels and the graphs of infinite degree are not in the
model), the **memory** the model measures is the memory of the *program* and not the
help, the **time** the model measures is the number of rounds until the goal holds, and
the goal is satisfiable and not trivial.  Since the 2b of hub task 320 (25 Nov 2026) it no
longer re-applies the generated obligations one by one: the six wrappers
(`obligation_<name>_statement`, `infinite_degrees_result_is_the_finite_claim`,
`open_labelled_treasure_hunt_0`) were retired with the rows they restated, and the file keeps
the source-audit table of hub tasks 319 and 320.  No row of this family is a refutation.

**Status line.**  The statuses of the rows below, and what they mean:

* `STATED ONLY` -- the obligation is stated over the model of its variant
  (`stmt_obligation_...`), and nothing is discharged: the coverage of the hunting agent
  of this file, which would discharge the six results in the weaker form the generated
  obligations ask for, is not proved.  For the `Claim`-shaped obligations -- the six
  results and the two optimality claims on the memory -- the model cannot settle them:
  the survey's bounds are bounds on the **cost** of the hunt in terms of quantities the
  model does not carry (`n^{2\theta}`, `w(s,v^*)`, `e(d)`, `C`, `d log \Delta`), and the
  program of the model has a **fixed** number of states, where the agents of the papers
  have unbounded memory.  A refutation that comes from the *shape* of a model is not a
  result about the survey, and none is recorded.
* `not stated` -- the generator states **no proposition** for the obligation (there is
  no Lean name for it): the survey records the measure as unknown or as a gap, and
  there is nothing to state.
* `PENDING model` -- the obligation cannot even be **stated** until the model of its
  variant carries the quantity its bound mentions: the **lower bounds** of the family
  are written in terms of the weight `w(s,v^*)` of the cheapest path *type*, of the
  quantity `e(d)`, and of the distance `d` from the start to the treasure, and the
  model of the assembler carries none of them.
* `DISCHARGED (trivially)` -- the generated obligation is a placeholder (`True`), so it
  is discharged by `trivial`; the survey's question is **not** answered, and the row is
  **not counted as proved or refuted** (the tracker of `site/build_progress.py` does not
  count it at all).
* A refutation that comes from the *shape* of a model is **not** a result about the
  survey.  No row of this family is a refutation.

| variant | the obligation of the survey | the Lean name | status | notes |
| --- | --- | --- | --- | --- |
| `finite` | result [TaShma2014Deterministic]: an agent with no help finds the treasure in every finite anonymous port-labelled graph, in cost `O(n^{2θ})` (Theorem 3.2) | -- (withdrawn, hub task 319) | NOT STATED — 25 Nov 2026 (hub task 319) | Thm 3.2 p.11: under ordinary UXS of length O(n^θ) on fixed-degree d-regular graphs (d ≥ 3), an infinite strongly universal exploration sequence with cover time O(n^{2θ}) from every suffix; the treasure may appear after the agent starts (§1.2 pp.2-3). The model places the treasure at round 0, has no regular-degree guard, and its reader ignores the round, so a time bound would be vacuous (RESULT_NOT_STATED reason). |
| `finite` | result [Xin2007Faster]: the same, in cost `O(n^{θ(1+1/a)})` for a fixed `a ≫ 1` | -- (withdrawn, hub task 319) | NOT STATED — 25 Nov 2026 (hub task 319) | Thm 4 p.14, fixed integer λ, cover time O_λ(n^{θ(1+1/λ)}), same premise; NOT STATED for the same reason. |
| `finite` | optimality of `time` (unknown: no lower bound in terms of `n` is recorded) | -- | not stated | nothing to state |
| `finite` | optimality of `memory` (unknown: memory is not studied in these papers) | -- | not stated | unknown: no tight agent-memory bound in n is recorded; [Xin2026Faster] Cor 9.7 p.18 streams T instructions with O(log(T+2)) working bits |
| `finite` | open question: treasure hunt without backtracking ("We do not know if an efficient solution is possible when backtracking is not allowed") | -- (withdrawn) | OPEN, NOT STATED — 25 Nov 2026 (hub task 319; was DISCHARGED (trivially), the placeholder True) | 'backtracking is not allowed' = the incoming port is hidden (Ta-Shma–Zwick §1.2 p.3); the model shows the entry port and has no delayed treasure. |
| `finite` | open question: do strongly universal traversal sequences exist? | -- (withdrawn) | OPEN, NOT STATED — 25 Nov 2026 (hub task 319; was DISCHARGED (trivially), the placeholder True) | Def 1.2 p.3 (every length-p(k) factor of one traversal word is a UTS) and §4 p.14 (equivalent to start-time-independent hunt, no entry port); traversal words are not the relative-port exploration words of Thm 3.2. |
| `infinite-degrees` | result [Pattanayak2024Treasure]: an agent with no help finds the treasure in every port-labelled graph of possibly infinite degree, in cost `O(w(s,v*))` (Theorem 2.1) | -- (withdrawn, hub task 320) | NOT STATED — 25 Nov 2026 (hub task 320) | Theorem 2.1 needs countably infinite degrees and the path-type weight `w(s,v*)`; the engine has finite graphs of bounded degree (`graphSizeOk_of_finite`) and no weight. Was STATED ONLY over the unlabelled model (`Proofs.lean` wrapper retired). |
| `infinite-degrees` | lower bound [Pattanayak2024Treasure] on `time`: `Ω(w(s,v*))` | -- | STATED ONLY — 2026-11-06 | the model carries neither the weight `w(s,v*)` of the cheapest path *type* nor the distance `d`: the bound cannot be stated over the model, and the model cannot settle it; the paper's own statement is proved in `Variants/TreasureHunt/InfiniteDegrees.lean` (`prop_2_1`, with `isWeight_child`): on the tree with all degrees infinite, every universal algorithm needs time `>= w/4` for arbitrarily large weights `w`.  It is **not bridged** to the generated model: that model has finite graphs only (`graphSizeOk_of_finite`), 0-based ports, a program with a fixed number of states, no weight, and no admitted instance of infinite degree; and the matching algorithm UTH (Theorem 2.1) is not formalised, so the paper-model lower bound would be `PROVED (VACUOUS)` in its own setting.  The row stays STATED ONLY
| `infinite-degrees` | optimality of `memory` (tight: no help is used) | -- (withdrawn, hub task 320) | NOT STATED — 25 Nov 2026 (hub task 320) | the survey's tightness is about help ("no help is used"); `M.bits` is program memory, so `Bound.exact 0` was not the survey's claim. Was STATED ONLY. |
| `infinite-degrees` | optimality of `time` (tight: optimal order of magnitude among universal algorithms) | -- | not stated | not formalised: the tightness is a statement about an order of magnitude, which the model does not measure |
| `labelled` | result [Bouchard2023Almost]: an agent with no help finds the treasure in every locally finite port-labelled graph with labelled nodes, in cost `O(e(d) log d)` | `Claims.treasure_hunt.obligation_Bouchard2023Almost_labelled_0` (bound at `model_labelled_firstHit_ballEdgesLog`) | PROVED (`LabelledRemaining.obligation_Bouchard2023Almost_labelled_0_at_model_proved`) (REVIEWED MODEL: `model_labelled_firstHit_ballEdgesLog`) (restricted: over the first-hit sibling model_labelled_firstHit_ballEdgesLog (the row's bound model; interim per hub task 320 C2); not over model_labelled) — hub task 913, accepted 7 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 25 Nov 2026 (hub task 320): STATED over `model_labelled_firstHit` (interim, #1364) | Theorem 5.1: one hunter, class `2 ≤ srcRadius w`, cost `O(e(d) log d)` with `d = max 2 dist(s, v*)` (`Model.WithNat "ballEdgesAtTreasureDistLog2"`); over the first-hit sibling `model_labelled_firstHit` (Survey/TreasureHunt/BallEdgesModel.lean), a declared stopgap: the family goal ignores the round, so over `model_labelled` every solver has time 0 (`labelled_time_eq_zero_of_solves`); the real fix is engine task #1364. |
| `labelled` | lower bound [Bouchard2023Almost] on `time`: `Ω(e(d))` | `Claims.treasure_hunt.obligation_lb_Bouchard2023Almost_labelled_0` (bound at `model_labelled_firstHit_ballEdges`) | PROVED (`RowsLabelled.obligation_lb_Bouchard2023Almost_labelled_0_at_model_proved`) (REVIEWED MODEL: `model_labelled_firstHit_ballEdges`) (restricted: stars of radius 2; Prop. 2.1 for every radius and density not formalised) — hub task 6151, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — 25 Nov 2026 (hub task 320): STATED over `model_labelled_firstHit` (interim, #1364) | Proposition 2.1: `Ω(e(r))`, the approved #52 preview verbatim (`Model.WithNat "ballEdgesBelowRadius"`; arbitrary team kept, time ≥ (e−1)/k is still Ω(e) for fixed k); over the first-hit sibling `model_labelled_firstHit` (Survey/TreasureHunt/BallEdgesModel.lean), a declared stopgap: the family goal ignores the round, so over `model_labelled` every solver has time 0 (`labelled_time_eq_zero_of_solves`); the real fix is engine task #1364. |
| `labelled` | optimality of `memory` (tight: no help is used) | -- (withdrawn, hub task 320) | NOT STATED — 25 Nov 2026 (hub task 320) | as for `infinite-degrees`: help-only tightness; program memory is not the survey's measure. Was STATED ONLY. |
| `labelled` | optimality of `time` (near: a `log d` factor) | -- | not stated | not formalised |
| `labelled` | open question: remove the `O(log d)` factor between `O(e(d) log d)` and `Ω(e(d))` | -- (withdrawn, hub task 320) | OPEN, NOT STATED — 25 Nov 2026 (hub task 320; was DISCHARGED (trivially), the placeholder True) | [Bouchard2023Almost] §7: the question needs the source's traversal cost over locally finite graphs (`OPEN_NOT_STATED`); unanswered. |
| `advice` | result [Miller2015Tradeoffs]: `O(d log(d·m/C) + log log m)` bits of advice buy the cost `C` | -- (withdrawn, hub task 319) | NOT STATED — 25 Nov 2026 (hub task 319) | No model: no advice interface. Thm 3.1 p.11 O(D log(De/C) + log log e) bits for cost ≤ C on arbitrary graphs, Thm 4.1 p.14 O(D log(e/C) + log log e) on trees, 3 ≤ D ≤ C ≤ e, nodes with distinct identities (§1 pp.1-2). Restating it is part of hub task 834. |
| `advice` | lower bound [Miller2015Tradeoffs] on `memory`: `Ω(d log(m/C))` bits | -- | STATED ONLY — 2026-11-06 | the model carries neither the distance `d` nor the number of edges `m` as a quantity of the measure: the bound cannot be stated over the model, and the model cannot settle it
| `advice` | optimality of `time` (tight: `C` is the measure to minimise) | -- | not stated | `C` is a parameter of the question, and not a function of the instance |
| `advice` | optimality of `memory` (near: a `log d` inside the first term) | -- | not stated | not formalised |
| `pebbles` | result [Gorain2022Pebble]: `O(d log Δ)` pebbles buy the cost `O(d log Δ + log³ Δ)` | `stmt_obligation_Gorain2022Pebble_pebbles_0`; `Proofs.lean`: `obligation_Gorain2022Pebble_pebbles_0_statement` (removed 12 Nov 2026 with the model, defect queue item 38) | PROVED (`PebblesRow.obligation_Gorain2022Pebble_pebbles_0`) — hub task 6537, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'), over the hand-written `model_pebbles_hunt`; the remarks to the right concern the generated model removed on 12 Nov 2026 | The model cannot settle the obligation: the **pebbles** are not in it (the `help` axis is not read by the assembler, `the_five_models_are_one`), and the distance `d` is not a quantity of the model.  The obligation over the model is stated in `Proofs.lean` (`obligation_Gorain2022Pebble_pebbles_0_statement`)
| `pebbles` | lower bound [Gorain2022Pebble] on `time`: `Ω(d log Δ)` | -- | STATED ONLY — 2026-11-06 | the model does not carry the distance `d` (it carries the degree `Δ`): the bound cannot be stated over the model, and the model cannot settle it
| `pebbles` | optimality of `memory` (unknown: no lower bound on the number of pebbles is recorded) | -- | not stated | nothing to state |
| `pebbles` | optimality of `time` (near: an additive `log³ Δ`) | -- | not stated | not formalised |

## The model, in detail

| piece | where it is | what it says |
| --- | --- | --- |
| the graph | `PortGraph` | a port-labelled graph: `deg : V → WithTop ℕ`, `port : V → ℕ → Option (V × ℕ)`, the ports of a node are exactly `0, …, deg v - 1`, the **involution property** (`port v p = some (w,q)` gives `port w q = some (v,p)`), no self-loops, and distinct ports lead to distinct neighbours |
| the instance | `Hunt` | the graph, the start node, the treasure node, and the ports of a path from the start to the treasure (`PathLeads`), which is the witness that the treasure is in the component of the start |
| the algorithm | `Agent`, `View` | a deterministic program with unbounded memory: it reads the view (degree, port of entry, and the label in the labelled variants) and either names a port to leave by or stays put.  The program is the same on every graph |
| the goal | `Goal` (of `Survey.TreasureHunt.Goal`), that is `Specs.FindsTreasure` | the agent reaches the treasure |
| the cost | `HuntCost`, `MoveCost`, `HuntCost` of the goal file | the number of edge traversals until the treasure is reached |
| the help | `AdviceBits`, `PebbleCount`, `NoHelpMeasure` (of the goal file) | the number of bits of advice, the number of pebbles, and `0` when the variant allows no help |
| the models | `model_finite`, `model_infinite_degrees`, `model_labelled`, `model_advice`, `model_pebbles` | one per variant, each with the assumptions the survey records for it |

The file also contains the **hunting agent** `huntAgent`: a uniform agent with
unbounded memory that enumerates the finite walks of ports from the start (`enc` and
`dec` encode and decode lists of ports, `dec (enc l) = l`), executes them one after
the other and walks back along the ports it came by.  Its **coverage** -- that it
stands on the treasure of every hunt -- is the statement that would discharge the six
obligations; the proof needs an invariant relating the agent's memory to the port walk
it is following (the `entryPorts` of the walk, and the `nthPort` lemmas that relate
the two), and that invariant is **not** proved in this file.

## The diagnosis of the models, in `MobilityMatters/Survey/TreasureHunt/Proofs.lean`

The file records what the models of the five variants can and cannot say.  Nothing in
it is a refutation of the survey: a refutation that comes from the *shape* of a model
is not a result, and none is recorded.

| what | the Lean name | what it says |
|---|---|---|
| the five models are **one model** | `the_five_models_are_one` | the variants differ on the `graph-size` (vacuous in the model), the `node-ids` and the `help`, and the assembler reads none of the three: the **advice** of [Miller2015Tradeoffs], the **pebbles** of [Gorain2022Pebble], the **node labels** of [Bouchard2023Almost] and the graphs of **infinite degree** of [Pattanayak2024Treasure] are not in the model |
| the `graph-size` axis is vacuous | `Assemble.GraphAgents.graphSizeOk_of_finite` | the instances of the assembler are finite graphs, so all three values of the axis hold |
| the **memory** the model measures is the memory of the *program* | `model_<variant>_bits` | `M.bits` counts the states, the carried data and the label of the agent; the survey's memory measure of this family is the **help** |
| the **time** the model measures is the number of rounds until the goal holds | `model_<variant>_time` | `M.time` is `instanceTime`, the least uniform bound on the time of the goal; the survey's bounds are written in terms of quantities the framework's `Bound` cannot state |
| the goal is **satisfiable** | `model_finite_solves_the_ring` | every admissible algorithm whose register is bounded on this instance meets the goal when the treasure sits at the starting node (in round `0`); the theorem explicitly assumes `RegBoundedOn` |
| the goal is **not trivial** | `idleExecution_not_finds` | the program that does nothing never meets the goal, when the treasure is elsewhere |
| the obligations, re-applied to the models | retired 25 Nov 2026 (hub task 320): `obligation_Pattanayak2024Treasure_infinite_degrees_0_statement`, `obligation_Bouchard2023Almost_labelled_0_statement`, `obligation_optimal_memory_{infinite_degrees,labelled}_statement`, `infinite_degrees_result_is_the_finite_claim` | the rows they restated are NOT STATED or restated over the first-hit sibling (hub task 320); no Lean dependents |
| the **two optimality claims** on the memory are one obligation | `the_two_memory_obligations_are_one` — **retired 12 Nov 2026**: the `labelled` model now shows node labels (audit item 3, `NodeIdsOk`), so it is no longer the model of `infinite-degrees`; `infinite_degrees_result_is_the_finite_claim`, which related the unlabelled models, was retired 25 Nov 2026 (hub task 320) | likewise for the two `Bound.exact 0` obligations |

The open questions of `finite` (hub task 319) and of `labelled` (hub task 320; its wrapper
`open_labelled_treasure_hunt_0` is retired) are no longer generated (OPEN, NOT STATED).

## Generator problems

1. **The three open questions are stated as `True`.**  In
   `Claims.treasure_hunt`, `open_finite_treasure_hunt_0`,
   `open_finite_treasure_hunt_1` and `open_labelled_treasure_hunt_0` are
   `def ... : Prop := True`.  A question ("we do not know whether ...") is not a
   proposition to be proved; it should be recorded as a statement of the *form* the
   answer would take, or not as an obligation at all.  As it stands, the three
   obligations are discharged trivially, and the file says so.  (Fixed: all three are
   OPEN, NOT STATED since hub tasks 319 and 320, 25 Nov 2026.)
2. **The time bounds of the six results are dropped.**  Each of the six obligations
   leaves the `time` measure unconstrained (`Bound.finite`), with the comment "the
   bound(s) ... could not be read off automatically".  The bounds are
   `O(n^{2θ})`, `O(n^{θ(1+1/a)})`, `O(w(s,v*))`, `O(e(d) log d)`, `C` and
   `O(d log Δ + log³ Δ)`: `O(n^{2θ})` and `O(n^{θ(1+1/a)})` are not even
   `O`-functions of a single quantity the framework can express (they mention the
   exponent `θ` of Reingold's sequences), `w(s,v*)` and `e(d)` are quantities of the
   instance that the framework's `Model` does not carry (it has `size`, `edges` and
   `degree` only), and `C` is a parameter of the *question* ("how many bits of advice
   buy a given cost `C`"), not a function of the instance.  So the obligations as
   generated say only "some algorithm finds the treasure", which is strictly weaker
   than the survey's results.
3. **The memory bound of the results of the variants without help is `Bound.exact 0`.**
   For `finite`, `infinite-degrees` and `labelled` the survey records the memory as
   `-` (it is not studied), and the generator turned that into "the memory measure is
   exactly `0`".  In this family the memory measure is the **help**, and "no help is
   used" does mean `0`, so the reading is right *for this family*; but the same
   reading would be wrong for a family whose memory measure is the agent's own
   memory, and the generator should say which reading it uses.
4. **The lower bounds of the family are not obligations at all.**  The survey records
   four lower bounds (`Ω(w(s,v*))`, `Ω(e(d))`, `Ω(d log(m/C))`, `Ω(d log Δ)`) and
   five optimality claims; none of the four lower bounds appears in
   `Claims.treasure_hunt` as a proposition, so there is nothing to discharge there.
   They should be statements of the form `Needs`/`NeedsWith` over the measures of the
   model -- but the model carries neither the weight `w(s,v*)` of the cheapest path
   *type*, nor the quantity `e(d)`, nor the distance `d` from the start to the
   treasure, so the rows are marked `STATED ONLY` with that reason: the model
   quantity first.  Two of the five optimality claims do appear, though: the tightness
   of the **memory** for the variants without help
   (`obligation_optimal_memory_infinite_degrees`, `obligation_optimal_memory_labelled`,
   both `Claim M (Bound.finite) (Bound.finite) (Bound.exact 0) (Bound.finite)`).  They
   are stated over the survey's interface, they are not instantiated over the model of
   their variant here, and nothing is proved about them: their rows read `STATED ONLY`.
   (In the assembled model the memory measure is the memory of the *program*, and not
   the help, so the generated obligation is not the survey's tightness.)  The other
   three optimality claims (on the **time**) are text only.

## What is not formalised

* the **universal exploration sequences** of Reingold, and with them the sharpness of
  the bounds of [TaShma2014Deterministic] and [Xin2007Faster];
* the **weight `w(s,v*)`** of the cheapest path *type* and the **port addressing**
  scheme of [Pattanayak2024Treasure], with the matching lower bound;
* the **quantity `e(d)`** and the algorithm of [Bouchard2023Almost];
* the **advice trade-off** of [Miller2015Tradeoffs] and the **pebble** bounds of
  [Gorain2022Pebble];
* the **coverage of the hunting agent** of this file, which would discharge the six
  results in the weaker form the generated obligations ask for.

## Current generated-obligation tracker (5 November 2026)

Six generated models use Assemble.GraphAgents; finite graphs, static execution, no node labels, advice or pebbles. Time measures rounds to the goal, not traversal cost; cited time bounds are dropped. The existing Proofs file states equivalences, not the six claims. The older five-variant status above predates the dynamic variant. The non-root TreasureHunt.lean model does not establish these generated claims.

| obligation | statement | status | reason |
|---|---|---|---|
| `obligation_TaShma2014Deterministic_finite_0` | uniform treasure finding on finite graphs; stated time bound omitted | NOT STATED — 25 Nov 2026 (hub task 319) | withdrawn: delayed treasure, regular-degree class and the θ bound have no model reading |
| `obligation_Xin2007Faster_finite_1` | uniform treasure finding; stated time bound omitted | NOT STATED — 25 Nov 2026 (hub task 319) | withdrawn: delayed treasure, regular-degree class and the θ bound have no model reading |
| `open_finite_treasure_hunt_0` | efficient hunt without backtracking | OPEN, NOT STATED — 25 Nov 2026 (hub task 319) | the placeholder True is withdrawn; question unanswered |
| `open_finite_treasure_hunt_1` | strongly universal traversal sequences | OPEN, NOT STATED — 25 Nov 2026 (hub task 319) | the placeholder True is withdrawn; question unanswered |
| `obligation_Pattanayak2024Treasure_infinite_degrees_0` | treasure finding with potentially infinite degrees | NOT STATED — 25 Nov 2026 (hub task 320) | withdrawn: finite bounded-degree engine, no path-type weight |
| `obligation_optimal_memory_infinite_degrees` | zero bits and treasure finding | NOT STATED — 25 Nov 2026 (hub task 320) | withdrawn: help-only tightness; bits count program memory |
| `obligation_Bouchard2023Almost_labelled_0` | one hunter, cost `O(e(d) log d)`, `2 ≤ srcRadius` | PROVED (`LabelledRemaining.obligation_Bouchard2023Almost_labelled_0_at_model_proved`) (REVIEWED MODEL: `model_labelled_firstHit_ballEdgesLog`) (restricted: over the first-hit sibling model_labelled_firstHit_ballEdgesLog (the row's bound model; interim per hub task 320 C2); not over model_labelled) — hub task 913, accepted 7 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 25 Nov 2026 (hub task 320) | STATED over `model_labelled_firstHit` (interim, #1364) |
| `obligation_lb_Bouchard2023Almost_labelled_0` | time `Ω(e(r))` (#52 preview) | PROVED (`RowsLabelled.obligation_lb_Bouchard2023Almost_labelled_0_at_model_proved`) (REVIEWED MODEL: `model_labelled_firstHit_ballEdges`) (restricted: stars of radius 2; Prop. 2.1 for every radius and density not formalised) — hub task 6151, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — 25 Nov 2026 (hub task 320) | STATED over `model_labelled_firstHit` (interim, #1364) |
| `obligation_optimal_memory_labelled` | zero bits and treasure finding | NOT STATED — 25 Nov 2026 (hub task 320) | withdrawn: help-only tightness |
| `open_labelled_treasure_hunt_0` | remove logarithmic gap | OPEN, NOT STATED — 25 Nov 2026 (hub task 320) | the placeholder True is withdrawn; question unanswered |
| `obligation_Miller2015Tradeoffs_advice_0` | treasure finding with advice | PROVED — 9 Dec 2026 (hub task 2977, `AdviceUpper.miller_graph_upper` over `model_advice_graph`, Thm 3.1) | Thm 4.1 (trees) PROVED — 14 Dec 2026 (hub task 3180, `AdviceUpper.miller_tree_upper` over `model_advice_tree`, bound `D (log₂(e/C) + 1) + log₂ log₂ e` per the 6 Dec ruling, by an alternative proof: the source's own proof has a gap) |
| `obligation_Gorain2022Pebble_pebbles_0` | treasure finding with pebbles | PROVED (`PebblesRow.obligation_Gorain2022Pebble_pebbles_0`) — hub task 6537, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'), over the hand-written `model_pebbles_hunt`; the remarks to the right concern the generated model removed on 12 Nov 2026 | `O(D log Δ)` pebbles and time `O(D log Δ + log³ Δ)` in the row since 27 Dec 2026 |
| `obligation_lb_Ayoubi2026Online_dynamic_0` | dynamic treasure-hunt impossibility | PROVED — 8 Dec 2026 (hub task 116, `DynamicRows.obligation_lb_Ayoubi2026Online_dynamic_0_proved` = `VertexPermutedTrap.lb_question`) | the generated unrestricted `Question` over the 1-interval dynamic engine (any-agent goal, `composeUDynGoal`, hub task 1177 2b of 8 Dec 2026). Deterministic agents only (randomized half NOT FORMALISED); star snapshots stand in for vertex-permuted rings, so "even in VP rings" is not carried; engine co-located view, weaker than the paper's. The source class (k agents at one node, k ≤ n-3) is proved as `VertexPermutedTrap.lb_questionOnT` but the row is not yet restated to it. |
| `obligation_optimal_time_dynamic` | dynamic treasure-hunt impossibility | PROVED — 8 Dec 2026 (hub task 116, `DynamicRows.obligation_optimal_time_dynamic_proved`) | same statement and scope as the row above |
| `open_dynamic_treasure_hunt_0` | VP window lower bound | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated True; question unanswered |
| `open_dynamic_treasure_hunt_1` | randomized competitive ratio | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated True; question unanswered |
| `open_dynamic_treasure_hunt_2` | extension beyond rings | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS | generated True; question unanswered |

Priority: (1) repair the model for dynamic snapshots and the team and start preconditions of the two dynamic claims; (2) implement finite-graph coverage and nonempty admission for the six identical weakened claims; (3) replace the help and graph models and restore the omitted cost bounds before attempting the actual survey results. The zero-memory rows measure a different property and should be repaired before proof.


## Implementation review — 6 November 2026

No generated result row was proved in this review. The six `VACUOUS` rows in the
current tracker are open-question placeholders generated as `True`, not proved lower
bounds; replacing them with the survey questions requires generator changes.

* **TaShma, Xin, Pattanayak, Bouchard, Miller and Gorain results:** examined and
  remain STATED ONLY — 2026-11-06. Their generated finite-bound claims reduce to
  one uniform solver on admitted connected finite graphs. The program can now use a
  natural-number register, contrary to older fixed-state descriptions above; however
  `graphTask` requires `RegBoundedOn` for the entire execution on each instance.
  An endless enumeration of walks with a growing register does not establish this.
  No such solver has been formalised here. The original cost/help bounds remain
  absent from these generated statements.
* **Infinite-degrees and labelled optimal memory:** examined and remain STATED ONLY
  — 2026-11-06. These require a uniform solver with `instanceBits = 0` on every
  world, a stronger and different assertion than zero advice or pebbles. The
  existing equivalence only relates the two obligations; it does not prove them.
* **Ayoubi dynamic lower bound and optimal time:** examined and remain STATED ONLY
  — 2026-11-06. Both are the unrestricted `Question` over a static graph engine.
  The paper's moving snapshots, common start and team restriction (at most `n-3`)
  are not encoded; proving an impossibility from this model's shape would not
  establish the survey result. The assembler needs time-indexed graph snapshots and
  the generator must include the stated team and starting-configuration restrictions.
* **Four static lower bounds listed in the earlier table:** no generated proposition
  exists; add distance, path-type weight, `e(d)`, and the appropriate advice/cost
  parameters and express the quantified lower bounds before bridging the papers.

The fixed-state statements in the older diagnostic prose should be read with the
register extension in mind: `usesReg` supplies a measured natural-number register,
and boundedness is required separately on each instance. The earlier standalone
`huntAgent` uses a different, unbounded-memory model and has no proved coverage
bridge to the generated GraphAgents model.

## Register obstruction for the proposed single-agent solver — 6 November 2026

The six static result rows remain **STATED ONLY** — 2026-11-06. Increasing
DFS and unrestricted enumeration do not meet `RegBoundedOn`: that predicate
bounds the register after treasure is found too. Fraigniaud et al. (2005),
Theorem 8, gives an obstruction for uniform single-agent exploration; applying
it here requires a formal node-coverage and engine bridge. The generated
`Bound.finite` agents slot also permits teams, so the single-agent argument
alone does not rule out every program the treasure-hunt model admits. The
team case remains to be investigated; no result row is booked on this evidence.

### Read on the admitted instances (defect queue item 30) — 12 Nov 2026

The generator now emits these rows as `ClaimT` with the same four bounds (`scripts/formalize.py`, `CLAIM_ADMITTED_FAMILIES`): a `Claim` read its memory and time bounds, and any agent or colour bound that reads the instance, on **every** world of the model, the non-admitted ones included.  The proofs of the rows booked PROVED carry over unchanged by `Claim.claimT_of_admitted` (`Formalization/TeamFromInstance.lean`; on the admitted instances the team of the run is the algorithm's and the colours do not depend on the instance); no booking changed.  Rows: `obligation_optimal_memory_infinite_degrees`, `obligation_optimal_memory_labelled`.


## Variants with no model (12 Nov 2026, defect queue item 38)

Since 12 Nov 2026 the generator gives no model to a variant whose effective value of an axis is one the engine carries but never reads (`UNIMPLEMENTED_VALUES` in `scripts/generate_models.py`; assumption audit of 12 Nov 2026, item 11).  Every obligation of such a variant is stated only; the theorems that used its model were removed (a `True` placeholder or a congruence between models).  This table overrides the rows above.

| Obligation | Variant | Status |
|---|---|---|
| `obligation_Miller2015Tradeoffs_advice_0` | `advice` | PROVED (`AdviceUpper.miller_graph_upper`) (REVIEWED MODEL: `model_advice_graph`) — hub task 2977, accepted 9 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'); Thm 3.1 p.11. Thm 4.1 p.14 (trees): PROVED (`AdviceUpper.miller_tree_upper`) (REVIEWED MODEL: `model_advice_tree`) — hub task 3180 (pieces #3715-#3720), accepted 14 Dec 2026 (same instruction); bound read as `D (log₂(e/C) + 1) + log₂ log₂ e` (ruling 6 Dec 2026); the source's proof does not establish its claim, the Lean proof is a new argument (one coloring index shared across levels). Before: NOT STATED — 25 Nov 2026 (hub task 319): no advice model (defect queue item 38); STATED ONLY — 12 Nov 2026: the variant had no model |
| `obligation_Gorain2022Pebble_pebbles_0` | `pebbles` | PROVED (`PebblesRow.obligation_Gorain2022Pebble_pebbles_0`) — hub task 6537, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'), over the hand-written `model_pebbles_hunt` (`Survey/TreasureHunt/PebbleModel.lean`, hub task 836); the source's bounds are proved there as `gorainUpper_holds` and `gorainLower_proved` (hub tasks 6469, 6468); since 27 Dec 2026 the row states both bounds, for one program, a variant of the paper's (`PebblesRow.row_with_source_bounds`). Earlier: STATED ONLY, 12 Nov 2026: the variant has no model (defect queue item 38): `help = pebbles`: the graph-agent engine has no pebbles to drop. Before: STATED ONLY |


## Live survey regeneration — 14 November 2026 (hub task 27)

Pinned problem record copied byte for byte from the live survey. Variant assumptions
and problem axes did not change; no model regeneration was needed. No existing Lean
statement changed and no declaration was removed. Source documentation changed as
listed below. No theorem was proved, and earlier model limitations still apply.

Reproduce this variant only:
`python3 scripts/formalize.py --family treasure-hunt --variant finite`.

| obligation | statement | status | reason |
|---|---|---|---|
| `obligation_Xin2026Faster_finite_2` | `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)` | NOT STATED — 25 Nov 2026 (hub task 319) | Thm 1.1 p.2 / Cor 8.1 p.12 delay O_ε(n^θ log n (log log n)^{1+ε}); Prop 8.2 p.12 cubic-multigraph reduction O(m^{θ₃} log m (log log m)^{1+ε}); delayed activation, fixed regular degree and the ε/θ parameters have no model reading |
| `open_finite_treasure_hunt_2` | `True` | OPEN, NOT STATED — 25 Nov 2026 (hub task 319) | both questions are Xin's: O(n^θ) unresolved (p.3), O(n^θ log n) open (p.20, §13 p.23); Cor 10.2 p.20 is a recurrence obstruction, not a lower bound |

Both declarations were absent. New signatures:
`def obligation_Xin2026Faster_finite_2 (M : Model) (hassumptions : M.assumptions = assumptions_finite) : Prop :=`
and
`def open_finite_treasure_hunt_2 (M : Model) (hassumptions : M.assumptions = assumptions_finite) : Prop :=`,
with bodies as in the table. The new open question asks whether the cover-time
factor can be reduced to one or log n; the recurrence obstruction is not a lower
bound for arbitrary SUESs.

Existing statements (old = new); source documentation changes:

- `obligation_TaShma2014Deterministic_finite_0` and
  `obligation_Xin2007Faster_finite_1` both remain
  `Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)`.
  The live record adds fixed Δ-regular graphs (Δ ≥ 3) to both result assumption
  lists and explains the degree reductions. Xin2007's role changes best → other.
  These result-level assumptions, like delayed treasure and incoming ports, are
  not encoded by the existing generator; equality of variant assumptions does
  not certify them. Both rows remain STATED ONLY.
- `open_finite_treasure_hunt_0` remains `True`; its question is unchanged, but
  the preceding time-optimality source note now describes the polylogarithmic gap.
  The comparison parser attaches that note to this declaration. Its VACUOUS label
  refers only to this unchanged placeholder, not a solution of the question.
- Superseded 25 Nov 2026 by hub task 319: the three finite results and the three
  finite open questions are no longer generated (RESULT_NOT_STATED / OPEN_NOT_STATED in
  scripts/formalize.py, reasons with theorem, page and premises).

Proof references: `Survey/TreasureHunt/Proofs.lean` has the unchanged placeholder
proof at line 384, the result equivalence chain at lines 480–496, and statement
equivalences at lines 529 and 538. These do not prove the survey time bounds and
none breaks: all referenced Lean bodies are unchanged. No proof file was edited. (25 Nov 2026, hub task 319: the placeholder theorems are deleted from Survey/TreasureHunt/Proofs.lean.)
Second pass against Xin2026Faster.pdf, Theorem 1.1, Corollary 8.1, Proposition 8.2,
and Corollary 10.2 confirms fixed regular degree, arbitrary activation, incoming
ports, cubic simulation measured in m, and the scope of the recurrence obstruction.
The new Claim omits these details and is expressly only a weakened statement.

## Survey batch of 21 Nov 2026: finite-state agent with pebbles (coordinator step 2b, hub task 629)

The family has two new axes, `agent-memory` (`finite`, `unbounded`) and `markers` (`none`,
`pebbles`).  The six earlier variants record `agent-memory = unbounded`, which is the graph-agent
engine's semantics (a program may keep an unbounded register, `usesReg`); `scripts/generate_models.py`
(`ENGINE_IMPLICIT_AXES`) drops that value, so their models and claims are unchanged.  The new
variant `line-pebbles` ([Dobrev2026Pebbles], `agent-memory = finite`, `markers = pebbles`) has no
generated model (the engine models neither a finite-state agent nor carried pebbles) but the
hand-written `model_line_pebbles` (`Survey/TreasureHunt/LinePebblesBinding.lean`, hub task 6536):
finite-state agent, memory slot = number of pebbles, size = edges = the distance `|z|`.  No lower
bound or tightness row may be read on it: the supply schedule can give the distance away
(`schedule_reveals_distance`).

| # | obligation (in `Claims.treasure_hunt`) | variant | the generated statement | status | notes |
|---|---|---|---|---|---|
| P1 | `obligation_Dobrev2026Pebbles_line_pebbles_0` | `line-pebbles` | `Claim M finite finite O(log log d) O(d log d)` (restated 26 Dec 2026) | PROVED (`LinePebblesBinding.Dobrev2026Pebbles_line_pebbles_0_at_model`) — hub task 6536, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'); restated with the source's bound 26 Dec 2026: `O(log log d)` pebbles and `O(d log d)` moves. Caveat: at the hand-written `model_line_pebbles`, where the number of pebbles in the bag depends on `d`; no lower bound may be read on that model. Earlier: proved (`LinePebblesBinding.Dobrev2026Pebbles_line_pebbles_0_at_model`) (NO GENERATED MODEL: over `MobilityMatters.Survey.TreasureHunt.LinePebblesBinding.model_line_pebbles`) — hub task 6536, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (NO MODEL); proof submitted 23 Dec 2026 (hub task 6536: `LinePebblesBinding.Dobrev2026Pebbles_line_pebbles_0_at_model`, MobilityMatters/Survey/TreasureHunt/LinePebblesBinding.lean, over the hand-written `model_line_pebbles`; independent automated review ok; coordinator acceptance pending) | Theorem 7 |
| P2 | `obligation_Dobrev2026Pebbles_line_pebbles_1` | `line-pebbles` | `∃ C, ∀ even K ≥ 4`, two pebbles, `time · K ≤ C d²` for large `d` (restated 26 Dec 2026) | PROVED (`LinePebblesBinding.Dobrev2026Pebbles_line_pebbles_1_at_model`) — hub task 6536, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'); restated with the source's bound 26 Dec 2026: at most `C d²/K` moves for large `d`, exactly two pebbles, `K` states. Caveat: even `K ≥ 4` only, as in the source's construction; upper half of Theorem 5. Earlier: proved (`LinePebblesBinding.Dobrev2026Pebbles_line_pebbles_1_at_model`) (NO GENERATED MODEL: over `MobilityMatters.Survey.TreasureHunt.LinePebblesBinding.model_line_pebbles`) — hub task 6536, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (NO MODEL); proof submitted 23 Dec 2026 (hub task 6536: `LinePebblesBinding.Dobrev2026Pebbles_line_pebbles_1_at_model`, MobilityMatters/Survey/TreasureHunt/LinePebblesBinding.lean, over the hand-written `model_line_pebbles`; independent automated review ok; coordinator acceptance pending) | Theorem 5 |

The open question is the placeholder `True` (VACUOUS).

## Pattanayak2026Rendezvous audit (hub task 2493, 8 Dec 2026)

| Variant | Row | Source and reading | Status |
|---|---|---|---|
| `finite` | Lower bound 0 | Corollary 3.6 (p. 14). The source counts rounds to reach the treasure, which is present at the start. The reader of `model_finite` ignores rounds (#319), so a solving algorithm satisfies its time bound at round zero. | NOT STATED |
