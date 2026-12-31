# `pattern-sequences` — the goal layer, and the status of the family's obligations

**Family:** `pattern-sequences` — 3 variants (`ssync-chirality`, the **standard**
one; `lights-async`; `dancing-sequential`), 5 obligations
(`data/problems/pattern-sequences.json`; the obligations are the
`Claims.pattern_sequences.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `pattern_sequences`).
The survey records two further **lower bounds** — the colour lower bound of
[Das2020Luminous] (Theorem 18) and the length bound of [Feletti2026Dancing] —
and three **open questions**, which the generator states as *text only*, because
their bounds mention quantities the model does not have; they are listed after
the table.
**Goal layer:** `MobilityMatters/Survey/PatternSequences/Goal.lean`
(module `MobilityMatters.Survey.PatternSequences.Goal`).

**Status of this file:** the *goal* of the family, its *measures* and its
*defaults* are now fixed in Lean, once, with the readings the variants need;
the *models* of the three variants, and therefore every obligation, are still
missing.  Every row of the table below is therefore **PENDING model**.

---

## 1. What the goal layer gives

The family is the **generalisation** of `pattern-formation`: the robots are given
a **sequence** of patterns $P_1, P_2, \dots, P_m$ and must form them in order,
repeatedly, with all the robots taking part in each.  Forming one pattern is the
case `m = 1`.  The specification of the family in the repository is
`MobilityMatters.Specs.FormsSequence` (`MobilityMatters/Specs/Plane.lean`,
tagged `-- problem: pattern-sequences`), which the goal layer **reuses** rather
than restates; what the goal layer adds is the readings of the goal, the
measures and the defaults.

The family has **one** goal, read in two ways, and **one goal per variant**:

| Lean declaration | signature | the reading |
|---|---|---|
| `Goal` | `{n m : ℕ} → 0 < m → (ℕ → Plane.Config n) → (Fin m → Multiset Plane.P) → Prop` | the robots form the patterns `F 0, …, F (m-1)` in order and begin again with `F 0`, for ever; this is `Specs.FormsSequence`, the specification tagged `-- problem: pattern-sequences` |
| `GoalDirect` | as `Goal` | the same, but up to a **direct** similarity — no **reflection**: the reading of the variants whose robots agree on their **chirality** |
| `GoalSsyncChirality` | as `Goal` | the goal of the **standard** variant `ssync-chirality` (oblivious robots, common chirality): `GoalDirect` |
| `GoalLightsAsync` | as `Goal` | the goal of the variant `lights-async` (luminous robots, common chirality): `GoalDirect` |
| `GoalDancingSequential` | as `Goal` | the goal of the variant `dancing-sequential` (luminous robots, **disoriented**): `Goal` |

with the supporting definitions:

| Lean declaration | signature | what it is |
|---|---|---|
| `Instance` | `ℕ → ℕ → Type` | an **instance**: the start `Config n`, the **sequence** `Fin m → Multiset P`, the condition `0 < m`, and the condition that every pattern of the sequence has as many points as there are robots (all the robots take part in each) |
| `Instance.goal` | `{n m : ℕ} → Instance n m → (ℕ → Plane.Config n) → Prop` | the goal of **one instance**: the run starts at the configuration of the instance and forms its sequence, for ever |
| `IsPattern` | `{n : ℕ} → Plane.Config n → Multiset Plane.P → Prop` | "the configuration **is** the pattern", in the reading of the family (a similarity, which may reverse the orientation) |
| `IsPatternDirect` | as `IsPattern` | the same, in the reading of the variants with a common chirality (a **direct** similarity) |
| `FormedBy` | `{n m : ℕ} → (ℕ → Plane.Config n) → (Fin m → Multiset Plane.P) → (Plane.Config n → Multiset Plane.P → Prop) → ℕ → Prop` | the whole sequence has been formed once by the round `t`: `m` increasing rounds at or before `t` at which the `m` patterns are formed |

The goal is also read on the runs that the Look–Compute–Move engine of
`Common/Round.lean` produces:

| Lean declaration | signature | the reading |
|---|---|---|
| `ExecGoal` | `{n : ℕ} → {sys : Common.System (Fin n)} → {S} → {alg : Common.Algorithm sys S} → Execution sys alg → {m : ℕ} → 0 < m → (Fin m → Multiset Plane.P) → sys.Pos = Plane.P → Prop` | the goal of the family, read on an **execution** of a Look–Compute–Move system whose positions are points of the plane |
| `ExecGoalDirect` | as `ExecGoal` | the direct reading, read on an execution |

The **measures** of the family (`pattern-sequences.json`, `measures`):

| Lean declaration | signature | the measure |
|---|---|---|
| `PatternTime` | `{n m : ℕ} → (hm : 0 < m) → (c : ℕ → Plane.Config n) → (F : Fin m → Multiset Plane.P) → (formed : Plane.Config n → Multiset Plane.P → Prop) → (∃ t, formed (c t) (F ⟨0, hm⟩)) → ℕ` | the survey's `time`, read on the **beginning** of the sequence: the first round at which the first pattern of the sequence is formed (rounds, for FSYNC and SSYNC) |
| `CycleTime` | `{n m : ℕ} → (c : ℕ → Plane.Config n) → (F : Fin m → Multiset Plane.P) → (formed : Plane.Config n → Multiset Plane.P → Prop) → (∃ t, FormedBy c F formed t) → ℕ` | the survey's `time`, read on the **whole** sequence: the least round by which the `m` patterns have been formed once |
| `EpochTime` | as `CycleTime`, plus `(ep : ℕ → ℕ)` | the same measure in **epochs**, for the variant `lights-async`, whose scheduler is ASYNC; the epoch index is read through `PatternFormation.EpochIndex` |
| `Colours` | `Plane.LightModel → ℕ → ℕ` | the survey's `colours`: the number of colours of the light of each robot, `0` for oblivious robots (it is the measure of the sibling family `pattern-formation`, `MobilityMatters.Survey.PatternFormation.Colours`, reused rather than restated) |

The **defaults** of the family — the survey's `standard` values (those of the
variant `ssync-chirality`) together with the value of every axis the JSON does
not fix — are `defaultAssumptions`; `defaultAssumptions_agrees` checks the seven
recorded assumptions against `Claims.pattern_sequences.assumptions_ssync_chirality`,
and `defaultAssumptions_contains` checks that the defaults fix all eleven axes.
The **ignored axes** of the family are `ignoredAxes`, which is empty
(`ignoredAxes_empty`): the JSON records an empty `ignore_axes`, so every axis of
the model *mobile robots in the plane* is read by the model of the variant.
`standardVariant` names the standard variant.

### What is proved there

* `goal_iff_formsSequence` — the goal of the family **is** the specification
  `Specs.FormsSequence`;
* `goalDirect_imp_goal` — the direct reading implies the reading of the family;
* `goalSsyncChirality_iff`, `goalLightsAsync_iff`, `goalDancingSequential_iff` —
  the goal of each variant is the reading it is given; `goals_agree` puts the
  three together;
* `goal_infinitelyOften` — the goal is a **perpetual** goal: every pattern of
  the sequence is formed in arbitrarily late rounds (the temporal operator of
  `Common/Goals.lean`, `InfinitelyOften`);
* `goal_formedBy` — the whole sequence is formed once in a finite number of
  rounds, so the **cycle time** is well defined;
* `goal_card` (with `similar_card`) — the goal **forces** every pattern of the
  sequence to have as many points as there are robots: the specification
  compares the *multiset* of the robots' positions with the pattern;
* the measures are the first success (`patternTime_spec`, `patternTime_le`) and
  the least round by which the sequence has been formed once (`cycleTime_spec`,
  `cycleTime_le`, `cycleTime_lower`, `formedBy_card`: the `m` patterns are
  formed at `m` different rounds, so the cycle takes at least `m - 1` rounds);
  the colour measure is `0` for the oblivious robots of the standard variant
  (`colours_oblivious`) and the number of colours of the light otherwise
  (`colours_of_light`);
* **non-vacuity**: the goal of every variant is met by a trivial instance —
  the two robots of `trivialRun` form the two patterns of `trivialSequence` in
  turn (`goal_satisfiable`, `goalDirect_satisfiable`,
  `goalSsyncChirality_satisfiable`, `goalLightsAsync_satisfiable`,
  `goalDancingSequential_satisfiable`, `instanceGoal_satisfiable`);
* **non-triviality**: no goal is met by every run — the two robots that stand
  at one and the same point never form the pattern of two distinct points
  (`goal_not_trivial`, `goalDirect_not_trivial`,
  `goalSsyncChirality_not_trivial`, `goalLightsAsync_not_trivial`,
  `goalDancingSequential_not_trivial`).

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`, checked).

The **inclusions between the values of the axes** are the ones of the shared
layers, and the goal layer does not repeat them: `Schedule.IsFSync.isSSync` and
`Schedule.IsSequential.isSSync` (scheduler), `Plane.seesLimited_of_unlimited`
(visibility), `Plane.PlaneNoFaults.crash` (faults), `Plane.Frames.monotone`
(frames), `Common.Multiplicity.strongDeterminesWeak`,
`Common.Multiplicity.weakDeterminesNone` and
`Common.Multiplicity.strongDeterminesNone` (multiplicity),
`Common.LightAccess.toPlane_ofPlane` and `Common.LUMI_subsumes` (memory),
`Plane.RigidMove.nonRigid` (movement).

### What the goal layer does **not** give

* the **model** of each of the three variants — a `Formalization.Model` whose
  `assumptions` are `Claims.pattern_sequences.assumptions_<variant>`, whose
  `goal` and `Solves` read the goal of this file, and whose `time` and
  `colours` are `PatternTime` (resp. `CycleTime`, `EpochTime`) and `Colours` —
  is **PENDING**, `MobilityMatters/Survey/PatternSequences/<Variant>.lean`;
* the **assembler** of the plane model — the `assemble` of `DESIGN.md`,
  §"Layer 2", which turns the values of the axes into a `Formalization.Model` —
  is **PENDING** (`MobilityMatters/Assemble/Plane.lean`; the assembler of the
  *search* model is the only one that exists);
* the **epoch index** of an asynchronous execution — the round at which each
  epoch ends, an epoch being one activation of every robot — is **PENDING**
  (the model layer: the engine of `Common/Round.lean` leaves the relation
  between a schedule and the rounds it induces to the domain layer);
* the **symmetricity** of a configuration and of a pattern — the largest `q`
  such that the points, grouped by the concentric circles centred at the centre
  of their smallest enclosing circle, split into regular `q`-gons, a point at
  that centre counting as a `1`-gon ([Das2015Sequences]; [Das2020Luminous],
  §II-B) — is **PENDING** (`MobilityMatters/Plane/Robots.lean`): it is the
  condition that characterises the sequences that oblivious robots can form
  ([Das2015Sequences]; [Das2020Luminous], Theorem 2), and it is a condition on
  the *instance*;
* the **contraction** reading of the goal — a pattern with *fewer* points than
  there are robots, which [Das2020Luminous] allows and the present
  specification does not — is **PENDING** in the *specifications* layer
  (`MobilityMatters/Specs/Plane.lean`): the paper defines "the robots have
  formed the pattern `P` at time `t`" by the *set* of the distinct occupied
  points, whereas `Specs.SimilarTo` compares the *multiset* of the positions of
  the robots with the pattern.  With the present specification every pattern of
  the sequence has as many points as there are robots (`goal_card`).

---

## 2. The obligations, one row each

`PENDING model` means: the obligation cannot even be stated over a model of the
family, because the model of the variant does not exist yet.  (It does **not**
mean that the goal and the measures are missing: those are fixed, in section 1.)

| # | variant | obligation (`Claims.pattern_sequences.…`) | what the survey records | goal in Lean | status |
|---|---|---|---|---|---|
| 1 | `ssync-chirality` | `obligation_Das2015Sequences_ssync_chirality_0` | result (introductory and current best) [Das2015Sequences]: a cyclic sequence of patterns is formable by oblivious robots exactly when all the patterns have the same symmetricity, a multiple of the start's; agents `-`, **0 colours**, memory `-`, time `finite` ("with distinct identifiers, any sequence of patterns of size at most `n`") | `GoalSsyncChirality` (= `GoalDirect`), `Colours OBLOT c = 0` | PROVED at the bound model `model_ssync_chirality` (24 Dec 2026): `Das2015.Assembly.result_row_at_model`, through `theorem1If` ([Das2015Sequences] Theorem 1, "if", p. 138); hub task 6851, Lean 8bf26c5e0. Series of one pattern NOT FORMALISED; gaps G1 to G5 of the written proof are closed by changed moves (disclosed in the file) |
| 2 | `ssync-chirality` | `obligation_optimal_colours_ssync_chirality` | optimality of `colours`: **tight**, `0` ("No colours") | `Colours OBLOT c = 0` | PROVED at the bound model `model_ssync_chirality` (24 Dec 2026): `Das2015.Assembly.colours_row_at_model`, through `theorem1If`; the lower half is `0 ≤ _`; hub task 6851, Lean 8bf26c5e0 |
| 3 | `lights-async` | `obligation_Das2020Luminous_lights_async_0` | result (introductory and current best) [Das2020Luminous]: a universal protocol forms **every formable sequence** (Theorem 17), under **weak chromatic multiplicity detection**; $\alpha(S)+\mu(S)+O(1)$ colours, time `finite` ("the number of colours is *bounded but not by a constant*") | `GoalLightsAsync` (= `GoalDirect`), `Colours LUMI c = c` | PROVED (`Assembly.row0`) — on the class `Feasible`, by our rules, not Algorithms 1 to 13; cite `Assembly.rule17_spec`; the row says only `finite`, the colour bound is `Assembly.theorem17Colours` (`K = 8`, the rule chosen after the instance); hub task 6870, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (bound 24 Dec 2026 to the hand-written `model_lights_async`, hub task 6844); on the repaired class; Theorem 17 for the printed class is refuted (`thm17_printed_false`); proof submitted 24 Dec 2026 (hub task 6870: `Lights.Assembly.row0`, MobilityMatters/Survey/PatternSequences/Lights/Assembly.lean, over the hand-written `model_lights_async`; independent automated review ok; coordinator acceptance pending) |
| 4 | `lights-async` | `obligation_lb_Das2020Luminous_lights_async_1` | lower bound on `time`: **impossible**; bottleneck *symmetry breaking* (Theorem 2 of [Das2020Luminous]: the sequences that violate the paper's symmetry conditions cannot be formed, even in FSYNC with rigid movements and whatever the number of colours) | `GoalLightsAsync` | PROVED (RESTRICTED: case (3) of Theorem 2 is read by size, `size(S_i) = n`, not as printed, `α(Γ) = α(S)`; `Lights.lb_row1`, hub task 6864, restated as `Theorem2` and booked by the coordinator 24 Dec 2026). Caveat: a closed proposition in the round model FSYNC with rigid moves, for every program and palette; it does not read `M`; the robots have chirality and weak multiplicity detection, consecutive patterns are not similar; the transfer to the asynchronous event engine is not proved, and case (2) says nothing for a one-point pattern. Earlier: STATED ONLY; as generated it was the negation of row 0 |
| 5 | `dancing-sequential` | `obligation_Feletti2026Dancing_dancing_sequential_0` | result (introductory and current best) [Feletti2026Dancing]: under a **sequential** scheduler, disoriented luminous robots perform every choreography of length up to $\binom{n+c-7}{c-4}$; **$c \ge 4$ colours**, time `finite` (non-rigid moves) | `GoalDancingSequential` (= `Goal`), `Colours LUMI c = c` | NEGATION PROVED — 24 Dec 2026 at the bound model `model_dancing_sequential` (hub task 6843): `Dancing.RowFalse.row_false` (hub task 6863, Lean 2d1bfb884). The generated row asks for one palette for every length; every program with `c` colours fails for `n = 2` on a choreography of `2c^2+1` points. This is a defect of the generated row, not of [Feletti2026Dancing]: the source statement is `Theorem2` (length bounded by the binomial coefficient), STATED ONLY, tasks #6860 to #6862 |
| 6 | `lights-async` | — (lower bound 0, not stated) | lower bound on `colours` [Das2020Luminous], Theorem 18 with eqs (2)-(4), p. 90596: fewer than $\max\{\alpha(S)/\min_i\alpha(S_i),\ \mu(S)^{1/\alpha(S)}\}$ colours do not suffice, even FSYNC and rigid | — | **REPORTED** (hub task 64, 16 Nov 2026): the record matches the paper, but the family has no variant model (no sequence instance; symmetricity classes $\alpha$ and multiplicity $\mu$ absent), so it is not stated; reviewed reason in `LOWER_NOT_STATED` of `scripts/formalize.py`; per-instance statement deferred to the follow-up model task |
| 7 | `dancing-sequential` | — (lower bound 0, not stated) | lower bound on `colours` [Feletti2026Dancing]: "with $c$ colours, length $\le \binom{n+c-1}{c-1}$" | — | **REPORTED** (hub task 64, 16 Nov 2026): the record overclaims the source. Theorem 1 (p. 8) is qualitative (no length bound: unsolvable under LUMI-SEQ); its proof exhibits one choreography of length $2(\binom{n+k-1}{k-1}+1)$ that defeats every algorithm, not that every longer sequence is unformable (p. 7: tight only "according to our algorithm"). Survey-data correction is a coordinator follow-up |

### The two lower bounds that the generated claims state as text only

* the **colour** lower bound of [Das2020Luminous] (Theorem 18): with `c`
  colours at least $\max\{\alpha(S)/\min_i \alpha(S_i),\
  \mu(S)^{1/\alpha(S)}\}$ are needed, and the bound holds even for fully
  synchronous robots with rigid movements.  The quantities $\alpha(S)$,
  $\mu(S)$ are parameters of the *sequence* `S` that the model does not have;
  the generator therefore states no proposition for it, and the **model layer**
  has to say what a sequence's $\alpha$ and $\mu$ are before the bound can be
  stated at all;
* the **length** bound of [Feletti2026Dancing]: with `c` colours no sequence
  longer than $\binom{n+c-1}{c-1}$ can be performed.  Again the bound mentions
  quantities the model does not have, so it is text only.

Both were reviewed by hub task 64 (16 Nov 2026) and are **REPORTED**, not stated
(rows 6 and 7 above): the first needs the family's variant model (a sequence
instance, symmetricity classes and the multiplicity $\mu$), the second records
more than [Feletti2026Dancing] Theorem 1 proves.  The generated comments carry
the reviewed reasons (`LOWER_NOT_STATED` of `scripts/formalize.py`).

### The three open questions of the survey (text only in the generated claims)

`open_ssync_chirality_pattern_sequences_0` ("Form a sequence of patterns in
ASYNC with oblivious robots", [Das2015Sequences]),
`open_lights_async_pattern_sequences_0` ("Close the gap between the colours
used and the lower bound of Theorem 18", [Das2020Luminous]) and
`open_lights_async_pattern_sequences_1` ("Pattern sequences with lights without
chirality, with faults, or self-stabilising", [Das2020Luminous]) are recorded by
the generator as text: they do not name a measure the model can state.  They
are **PENDING model** in the same sense as the table above.

---

## 3. The assumptions of each variant, and where they are realised

| variant | assumptions (JSON) | Lean components |
|---|---|---|
| `ssync-chirality` (the **standard** variant) | body = point; visibility = unlimited; opacity = transparent; faults = none; scheduler = ssync; frames = chirality; movement = rigid | goal `GoalSsyncChirality` (= `GoalDirect`); body = point → `Plane.PointConfig`; visibility = unlimited → `Plane.SeesUnlimited`; opacity = transparent → `Plane.SeesTransparent`; faults = none → `Plane.PlaneNoFaults`; scheduler = ssync → `Schedule.IsSSync`; memory = oblivious → `Plane.OBLOT` (default); frames = chirality → `Plane.CommonChirality`; movement = rigid → `Plane.RigidMove`; multiplicity = none → `Common.Multiplicity.none` (default); algorithm = deterministic → `Plane.DeterministicCompute` (default); ids = anonymous → `Plane.AnonymousRobots` (default); measures `PatternTime`, `CycleTime`, `Colours`; defaults `defaultAssumptions` |
| `lights-async` | body = point; visibility = unlimited; opacity = transparent; faults = none; memory = lights; frames = chirality; (title: ASYNC, non-rigid) | goal `GoalLightsAsync` (= `GoalDirect`); body = point → `Plane.PointConfig`; visibility = unlimited → `Plane.SeesUnlimited`; opacity = transparent → `Plane.SeesTransparent`; faults = none → `Plane.PlaneNoFaults`; scheduler = async → `Schedule.IsAsync`; memory = lights → `Plane.LUMI`; frames = chirality → `Plane.CommonChirality`; movement = non-rigid → `Plane.NonRigidMove` (δ); multiplicity = weak → `Common.Multiplicity.weak` (the result of the variant assumes "weak chromatic multiplicity detection"); algorithm = deterministic → `Plane.DeterministicCompute` (default); ids = anonymous → `Plane.AnonymousRobots` (default); measures `PatternTime`, `CycleTime`, `EpochTime`, `Colours` |
| `dancing-sequential` | body = point; visibility = unlimited; opacity = transparent; faults = none; memory = lights; scheduler = sequential; multiplicity = strong; (title: disoriented, non-rigid) | goal `GoalDancingSequential` (= `Goal`); body = point → `Plane.PointConfig`; visibility = unlimited → `Plane.SeesUnlimited`; opacity = transparent → `Plane.SeesTransparent`; faults = none → `Plane.PlaneNoFaults`; scheduler = sequential → `Schedule.IsSequential`; memory = lights → `Plane.LUMI`; frames = none → `Plane.NoAgreement`; movement = non-rigid → `Plane.NonRigidMove` (δ); multiplicity = strong → `Common.Multiplicity.strong`; algorithm = deterministic → `Plane.DeterministicCompute` (default); ids = anonymous → `Plane.AnonymousRobots` (default); measures `PatternTime`, `CycleTime`, `Colours` |

The family **ignores no axis**: the `ignore_axes` of `pattern-sequences.json` is
the empty list, so every axis of the model *mobile robots in the plane* is read
by the model of the variant.  The four axes the JSON does not fix (memory,
multiplicity, algorithm, ids) take the level-`0` value of the axis, and those
are the `defaults` of the family (`defaultAssumptions`); the empty list of
ignored axes is `ignoredAxes` (`ignoredAxes_empty`).

---

## 4. What the model of the variants still needs

| variant | the missing component | it will come from |
|---|---|---|
| all three | the **model** of the variant: a `Formalization.Model` whose `assumptions` are `Claims.pattern_sequences.assumptions_<variant>`, whose `goal` and `Solves` read the goal of this file, and whose `time` and `colours` are `PatternTime` (resp. `CycleTime`, `EpochTime`) and `Colours` | `MobilityMatters/Survey/PatternSequences/<Variant>.lean` (PENDING) |
| all three | the **assembler** of the plane model, so that the model is generated from the values of the axes rather than written by hand (`DESIGN.md`, §"Layer 2") | `MobilityMatters/Assemble/Plane.lean` (PENDING) |
| `lights-async` | the **epoch index** of an asynchronous execution (an epoch is one activation of every robot) | the model layer (PENDING) |

The obligations need, on top of the model:

* for the **results** (rows 1, 3 and 5): the algorithms of the papers — the
  *synchronous* protocol of [Das2015Sequences] for oblivious robots, the
  universal protocol of [Das2020Luminous] (Algorithm 1, `PATTERNSEQUENCE`),
  and the *dancing* protocol of [Feletti2026Dancing], which uses a coloured
  counter to keep track of the pattern being formed;
* for the **lower bound** (row 4): the **symmetricity** of a configuration and
  of a pattern, and the condition of Theorem 2 of [Das2020Luminous]
  (`size(S_i) > n`; `q(S_j⁻)` not a multiple of `q(θ₀)`; the mixture of central
  and non-central patterns) — a condition on the *instance*, and therefore a
  precondition of the obligation;
* for the **optimality** (row 2): nothing beyond the model: the colour measure
  of the oblivious robots is `0` (`colours_oblivious`), so the claim is that no
  algorithm uses fewer than `0` colours.

---

## 5. Notes for the main session

* **Count.** `Claims.pattern_sequences` contains **5** obligations: three
  results, one lower bound (the impossibility of [Das2020Luminous],
  Theorem 2) and one optimality claim (the tightness of the number of
  colours).  The row of `verify/survey/STATUS.md` for this family says `5` as
  well; the two agree.  The colour lower bound of Theorem 18 and the length
  bound of [Feletti2026Dancing] are *not* among them: the survey's own bounds
  mention quantities the model does not have, so the generator keeps them as
  text (see above).  The three open questions are text only as well.
* **The module is in the library**: `MobilityMatters.lean` imports
  `MobilityMatters.Survey.PatternSequences.Goal`, and the module builds on its
  own (`lake build MobilityMatters.Survey.PatternSequences.Goal`).  The status
  cell of `verify/survey/STATUS.md` for this family reads `goal in the library;
  models pending`.
* **Shared with the sibling family.** The goal layer reuses, and does not
  redefine, the pieces that the family `pattern-formation` already has:
  `MobilityMatters.Survey.PatternFormation.IsDirectSimilarity` and
  `SimilarToDirect` (the direct reading), `PatternFormation.Colours` (the
  colour measure) and `PatternFormation.EpochIndex` (the epoch index).  The
  specification `Specs.FormsSequence` is in
  `MobilityMatters/Specs/Plane.lean` and is used as it is; it is also the
  representative of the assumption `mobile-robots-in-the-plane/movement/rigid`
  in `MobilityMatters/Representatives.lean`.
* **The next step for this family** is the model layer: one
  `MobilityMatters/Survey/PatternSequences/<Variant>.lean` per variant, with
  `model_<variant> : Formalization.Model`,
  `assumptions := Claims.pattern_sequences.assumptions_<variant>`, and the
  `Solves` predicate reading the goal of this file.

---

## 6. References

* [Das2015Sequences]: Shantanu Das, Paola Flocchini, Nicola Santoro, Masafumi
  Yamashita.  *Forming sequences of geometric patterns with oblivious mobile
  robots.*  Distributed Computing 28(2):131–145 (PODC 2010);
  doi:10.1007/s00446-014-0220-9.  (The characterisation of the sequences
  formable by oblivious robots: the symmetricity condition; the results of the
  standard variant.)
* [Das2020Luminous]: Shantanu Das, Paola Flocchini, Giuseppe Prencipe, Nicola
  Santoro.  *Forming Sequences of Patterns With Luminous Robots.*  IEEE Access
  8:90577–90597 (2020); doi:10.1109/ACCESS.2020.2994052.  §II-A (the model,
  the schedulers), §II-B (configurations, symmetricity, patterns,
  choreographies), Theorem 2 (the sequences that cannot be formed), Theorem 17
  (the universal protocol), Theorem 18 (the colour lower bound).
* [Feletti2026Dancing]: Caterina Feletti, Paola Flocchini, Debasish
  Pattanayak, Giuseppe Prencipe, Nicola Santoro.  *Universal Dancing by
  Luminous Robots Under Sequential Schedulers.*  SIROCCO 2026, pp. 292–312;
  doi:10.1007/978-3-032-26465-7_16; arXiv:2508.15484.  §2.3 (choreographies),
  §2.4 (the Dancing problems), §2.5 (the coloured counter and the length of
  the choreographies).
* [Suzuki1999Formation]: Ichiro Suzuki, Masafumi Yamashita.  *Distributed
  anonymous mobile robots: formation of geometric patterns.*  SIAM Journal on
  Computing 28(4):1347–1363 (1999); doi:10.1137/S009753979628292X.  §2 (the
  Look–Compute–Move model, the similarity of a pattern, the chirality).
* [Dieudonne2010Leader]: Yoann Dieudonné, Franck Petit, Vincent Villain.
  *Leader election problem versus pattern formation problem.*  DISC 2010,
  pp. 267–281; doi:10.1007/978-3-642-15763-9_26.  §3 (the chirality tells the
  mirror image of a pattern from the pattern itself).

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Das2015Sequences_ssync_chirality_0` | `ssync-chirality` | The survey records pattern sequences [Das2015Sequences] with 0 colours, finite time. | PROVED at the bound model `model_ssync_chirality` (24 Dec 2026): `Das2015.Assembly.result_row_at_model`, through `theorem1If` ([Das2015Sequences] Theorem 1, "if", p. 138); hub task 6851, Lean 8bf26c5e0. Series of one pattern NOT FORMALISED; gaps G1 to G5 of the written proof are closed by changed moves (disclosed in the file) |
| `obligation_Das2020Luminous_lights_async_0` | `lights-async` | The survey records pattern sequences [Das2020Luminous] with $\alpha(S)+\mu(S)+O(1)$ colours, finite time. | PROVED (`Assembly.row0`) — on the class `Feasible`, by our rules, not Algorithms 1 to 13; cite `Assembly.rule17_spec`; the row says only `finite`, the colour bound is `Assembly.theorem17Colours` (`K = 8`, the rule chosen after the instance); hub task 6870, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (bound 24 Dec 2026 to the hand-written `model_lights_async`, hub task 6844); on the repaired class; Theorem 17 for the printed class is refuted (`thm17_printed_false`); proof submitted 24 Dec 2026 (hub task 6870: `Lights.Assembly.row0`, MobilityMatters/Survey/PatternSequences/Lights/Assembly.lean, over the hand-written `model_lights_async`; independent automated review ok; coordinator acceptance pending) |
| `obligation_Feletti2026Dancing_dancing_sequential_0` | `dancing-sequential` | The survey records pattern sequences [Feletti2026Dancing] with $c \ge 4$ colours, finite time. | NEGATION PROVED — 24 Dec 2026 at the bound model `model_dancing_sequential` (hub task 6843): `Dancing.RowFalse.row_false` (hub task 6863, Lean 2d1bfb884). The generated row asks for one palette for every length; every program with `c` colours fails for `n = 2` on a choreography of `2c^2+1` points. This is a defect of the generated row, not of [Feletti2026Dancing]: the source statement is `Theorem2` (length bounded by the binomial coefficient), STATED ONLY, tasks #6860 to #6862 |
| `obligation_lb_Das2020Luminous_lights_async_1` | `lights-async` | Survey lower bound [Das2020Luminous] on the measure `time`: at least \text{impossible}. | PROVED (RESTRICTED: case (3) of Theorem 2 is read by size, `size(S_i) = n`, not as printed, `α(Γ) = α(S)`; `Lights.lb_row1`, hub task 6864, restated as `Theorem2` and booked by the coordinator 24 Dec 2026). Caveat: a closed proposition in the round model FSYNC with rigid moves, for every program and palette; it does not read `M`; the robots have chirality and weak multiplicity detection, consecutive patterns are not similar; the transfer to the asynchronous event engine is not proved, and case (2) says nothing for a one-point pattern. Earlier: STATED ONLY; as generated it was the negation of row 0 |
| `obligation_optimal_colours_ssync_chirality` | `ssync-chirality` | the measure `colours` of the variant "Oblivious, SSYNC, chirality" is tight. No colours. | PROVED at the bound model `model_ssync_chirality` (24 Dec 2026): `Das2015.Assembly.colours_row_at_model`, through `theorem1If`; the lower half is `0 ≤ _`; hub task 6851, Lean 8bf26c5e0 |
| `open_lights_async_pattern_sequences_0` | `lights-async` | Close the gap between the colours used and the lower bound of Theorem 18 [Das2020Luminous]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_lights_async_pattern_sequences_1` | `lights-async` | Pattern sequences with lights without chirality, with faults, or self-stabilising [Das2020Luminous]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_ssync_chirality_pattern_sequences_0` | `ssync-chirality` | Form a sequence of patterns in ASYNC with oblivious robots [Das2015Sequences]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
