# Energy distribution: the obligations of the family

**Family:** `energy-distribution-amoebots` — 1 variant, 2 obligations
(`data/problems/energy-distribution-amoebots.json`; the obligations are the
`Claims.energy_distribution_amoebots.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `energy_distribution_amoebots`),
plus **one lower bound** and **one optimality record** that the generator states as
*text only*, because the bound mentions a quantity the model does not have; they
are listed after the table.
**Goal layer:** `MobilityMatters/Survey/EnergyDistributionAmoebots/Goal.lean`
(module `MobilityMatters.Survey.EnergyDistributionAmoebots.Goal`).

**Status of this file:** the *goal* of the family and its *measures* are now fixed
in Lean, once, with the readings the variant needs; the *model* of the variant,
and therefore every obligation, is still missing.  **No obligation is discharged**,
and none is even *stated* over a model: the family has no concrete model yet —
`MobilityMatters/Survey/EnergyDistributionAmoebots/Unfair.lean` is PENDING.  An
obligation can only be written down over the model of its variant, so every row
below has the status **PENDING model**; there is no other status in this file.

The goal the obligations are about is the family's own: the **energy** of the
system must be **distributed**, so that every **particle** can act again and
again.  The spec predicate of the family is `Specs.DistributesEnergy` (tagged
`-- problem: energy-distribution-amoebots`), and the goal of the family is that
predicate; the reading the survey's `statement` gives to the variant — the
*unfair adversary* of [Weber2023Energy] — is `GoalUnfair`.  Both ask for the same
goal (`goalUnfair_iff_goal`): what the adversary may do changes, what the
particles must achieve does not.

**Statuses.**

* **PENDING model** — the obligation is recorded in `Claims.lean` over the
  survey's generic interface, and it cannot be discharged until the **model of
  its variant** exists (`MobilityMatters/Survey/EnergyDistributionAmoebots/Unfair.lean`).
  The survey's own words are in the docstring of the obligation.

| # | variant | obligation (`Claims.energy_distribution_amoebots.…`) | what the survey records | goal in Lean | status |
|---|---|---|---|---|---|
| 1 | `unfair` | `obligation_Daymude2021Energy_unfair_0` | result (best) [Daymude2021Energy]: "Introductory and current best (Theorem 8); a self-stabilising spanning forest tolerates crash failures"; time `O(n)`, agents –, memory – | `GoalUnfair` (= `Goal` = `Specs.DistributesEnergy`), measure `time` | PROVED (`RowsUnfairEnergySharing.obligation_Daymude2021Energy_unfair_0_at_model_proved`) — hub task 7088, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the energy layer `EnergySharing.model_energySharing`, one class of instances for each capacity and transfer rate with `0 < α ≤ κ`; the constant depends on `κ/α` (one constant for all is impossible, `EnergySharing.not_Daymude2021Energy_unfair_0_every_ratio`); the fair order of the source (p. 4), not an unfair adversary; the recharge argument is ours, in place of Lemmas 3, 5, 6. |
| 2 | `unfair` | `obligation_Weber2023Energy_unfair_1` | result (other) [Weber2023Energy]: "Theorem 4: $T_A(n)$ is the running time of the energy-agnostic algorithm. Composes with the concurrency control framework"; time `O(n^2\,T_A(n))`, agents –, memory – | `GoalUnfair` (= `Goal`), measure `time` (left unconstrained by the generator) | PENDING model |

The generator could not read the bound `O(n^2\,T_A(n))` off automatically, so
obligation 2 leaves the measure `time` unconstrained (`Bound.finite`); the
survey's own bound is in the text above the obligation in `Claims.lean`.

The **records that `Claims.lean` states as text only** are listed here so that
no record of the survey is lost; the survey's own words are in `Claims.lean`.

| # | variant | record | kind | paper | what the survey records | status |
|---|---|---|---|---|---|---|
| 3 | `unfair` | — (no proposition in `Claims.lean`) | lower bound | [Daymude2021Energy] | the measure `time` is at least `\Omega(n/s)`; bottleneck: **distance**; the preconditions: *Theorem 9* and *$s$ energy sources* | PENDING model |
| 4 | `unfair` | — (no proposition in `Claims.lean`) | optimality | — | the measure `time` is **gap**: "`O(n)` against `\Omega(n/s)`: a factor $s$" | PENDING model |

Row 3 carries two **preconditions** that the survey records and the model cannot
state: the bound is *Theorem 9* of [Daymude2021Energy] and it is about the
systems with *$s$ energy sources*.  The bound `\Omega(n/s)` mentions a quantity
the model does not have — the model knows only the size, the number of agents and
the degree of the instance — so no proposition is stated for it.  As `DESIGN.md`
asks, a precondition is a hypothesis of the **obligation**, not part of the
model; it is recorded here.

The survey records **no** open question for this family (`open` is empty).

---

## 1. What the goal layer gives

| Lean declaration | signature | the reading |
|---|---|---|
| `Run` | `{ι : Type*} → Type` | a **run** of the family: the **battery** of every particle, the energy every particle **harvests**, and the particles that perform an **action**, round by round |
| `State` | `{ι : Type*} → Type` | the state of the system in one round |
| `Stressed` | `{ι : Type*} → Run ι → ℕ → ℕ → ι → Prop` | the particle is **stressed**: its battery holds less energy than its next action costs |
| `StaysStressed` | `{ι : Type*} → Run ι → ℕ → ι → ℕ → ℕ → Prop` | the particle stays stressed for `k` consecutive rounds |
| `Goal` | `{ι : Type*} → [Fintype ι] → (sources : Set ι) → (cost : ℕ) → Run ι → Prop` | the goal of the family — this is `Specs.DistributesEnergy`, the specification tagged `-- problem: energy-distribution-amoebots` |
| `GoalUnfair` | as `Goal` | the goal of the variant `unfair`: the same specification (`goalUnfair_iff_goal`) |
| `GoalTemporal` | `{ι : Type*} → (cost : ℕ) → Run ι → Prop` | the goal in the temporal vocabulary of `Common/Goals.lean`: every action is paid for, from the beginning on, and the particles act in arbitrarily late rounds |
| `GoalStressed` | as `GoalTemporal` | the goal in the paper's own words: no particle stays stressed for more than `k` consecutive rounds, and the particles keep acting |
| `ExecGoal` | `{ι : Type*} → [Fintype ι] → {sys : Common.System ι} → {S} → {alg : Common.Algorithm sys S} → Execution sys alg → Set ι → ℕ → (ι → S → ℕ) → (ℕ → ι → ℕ) → Prop` | the goal of the family read on an **execution** of the Look–Compute–Move engine: the battery is read from the internal state of the particle, the actions are the activations of the scheduler |

with the supporting definitions `Run.states` (the states of a run, round by
round) and `Goal`/`GoalUnfair` themselves.

The **measures** of the family (the survey records the single measure `time`,
"asynchronous rounds"):

| Lean declaration | signature | the measure |
|---|---|---|
| `EnergyTime` | `{ι : Type*} → (cost : ℕ) → Run ι → (∃ t, ∀ p, cost ≤ r.energy t p) → ℕ` | the **time of first success** of `MobilityMatters/Common/Goals.lean`: the first round in which every particle can pay for its next action |
| `StressFreeTime` | `{ι : Type*} → (cost : ℕ) → Run ι → (∃ T, ∀ t ≥ T, ∀ p, ¬ Stressed r cost t p) → ℕ` | the least round from which on no particle is stressed — the paper's "no particle remains stressed for more than `t` asynchronous rounds", with `t` the measure |

The **defaults** of the family:

| Lean declaration | signature | the default |
|---|---|---|
| `surveyAssumptions` | `String → Formalization.Assumptions` | the assumptions the survey records for the variant `unfair`: memory = constant, scheduler = sequential (`surveyAssumptions_agree`) |
| `defaultsFor` | `String → Formalization.Assumptions` | the axes the variant does not record: orientation = none, algorithm = deterministic, shape = holes, connectivity = connected |
| `variantAssumptions` | `String → Formalization.Assumptions` | the assumptions of a variant: the recorded ones and the defaults |
| `standardAssumptions` | `Formalization.Assumptions` | the survey's `standard` values — those of the variant `unfair` — together with the defaults (`standardAssumptions_agree`, `standardAssumptions_has_every_axis`) |
| `ignoredAxes` | `Formalization.Assumptions` | the **ignored axes**: the survey's data records none for this family (`ignore_axes` is absent from the problem file, that is, empty), so every axis of the model *programmable matter* means something for an energy distribution (`ignoredAxes_empty`) |

### What is proved there

* the goal of the family **is** the specification `Specs.DistributesEnergy`
  (`goal_iff_specs`), and the goal of the variant `unfair` is the goal of the
  family (`goalUnfair_iff_goal`);
* the **halves** of the specification: every action is paid for (`goal_pays`),
  energy enters only at the sources (`goal_harvest_only_at_sources`), energy is
  conserved (`goal_conserves_energy`), and every particle acts again and again
  (`goal_acts_forever`);
* the **temporal readings**: the specification implies the temporal goal
  (`goal_imp_goalTemporal`), and the goal of the paper in its own words is
  `GoalStressed` (`goal_imp_goalStressed`);
* the goal **on an execution** of the Look–Compute–Move engine (`ExecGoal`): the
  battery is read from the internal state of the particle and the actions are the
  activations of the scheduler; under the **sequential** scheduler every particle
  is activated again and again, so the liveness half of the goal holds for every
  execution (`execGoal_acts_forever`), and the safety half is `execGoal_pays`;
* the **measures**: `energyTime_spec`, `energyTime_le`, `stressFreeTime_spec`,
  `stressFreeTime_le`;
* the **inclusions** between the values of the axes the family uses:
  `sequential_is_strong`, `strong_is_weak` (scheduler);
  `full_imp_commonDirection`, `commonDirection_chirality_imp_full` (orientation);
  `obliviousAsConstant`, `obliviousAsConstant_compute` (memory: an oblivious rule
  is a constant-memory rule with a one-element memory);
  `deterministicAsRandomized`, `deterministicAsRandomized_coin` (randomness: a
  deterministic rule is a randomized rule that ignores the coin);
  `simplyConnected_imp_connected` (shape); `staysConnected_imp_connectedAtEnds`
  (connectivity);
* the **sanity lemmas**: every reading of the goal is met on a trivial instance —
  one particle, which is a source, with a full battery, harvesting and acting in
  every round — (`trivialRun_goal`, `trivialRun_goalUnfair`,
  `trivialRun_goalTemporal`, `trivialRun_goalStressed`) — and no reading is met by
  every run: a particle that acts with an **empty battery** and a battery that
  **fills out of nothing** both fail the goal (`not_goal_of_emptyRun`,
  `not_goalUnfair_of_emptyRun`, `not_goal_of_freeEnergyRun`,
  `not_goalStressed_of_emptyRun`, `not_goalTemporal_of_emptyRun`,
  `goal_not_trivial`, `goalUnfair_not_trivial`, `goalTemporal_not_trivial`,
  `goalStressed_not_trivial`).

All the declarations depend only on `propext`, `Classical.choice` and
`Quot.sound` (`#print axioms`, checked).

---

## 2. What the goal layer does **not** give

* the **model of the variant** — the assumptions of the variant, its
  Look–Compute–Move system with a **battery** in the state of each particle, the
  energy a particle passes to a neighbour, the frames, the schedule and the
  **unfair adversary** — is **PENDING**
  (`MobilityMatters/Survey/EnergyDistributionAmoebots/Unfair.lean`).  Every
  obligation of the table above is stated over such a model, so none of them can
  be written down, let alone proved, before it exists;
* the **amoebot system with a battery**: `Matter.amoebaSystem`
  (`MobilityMatters/Matter/LCM.lean`) has `Light := Unit` and a free state; the
  *battery* of a particle — its energy level — is part of the particle's own
  constant-size memory, and the energy it passes to a neighbour is not modelled
  at all: **PENDING** in `MobilityMatters/Matter/LCM.lean`;
* the **assembler of programmable matter**, `MobilityMatters/Assemble/Matter.lean`:
  **PENDING**;
* the **relation between the rounds of the engine and the asynchronous rounds** of
  [Daymude2021Energy] ("an asynchronous round is complete once every particle has
  been activated at least once", §1.2), which the engine of `Common/Round.lean`
  leaves to the domain layer (`MobilityMatters/Matter/LCM.lean`);
* the **energy-agnostic algorithm** `A` and its running time `T_A(n)` of
  [Weber2023Energy], Theorem 4: the transformation of an energy-agnostic
  algorithm into an energy-constrained one is part of the **model** layer, and its
  running time is the measure the second obligation is about;
* the **precondition of row 3** — the systems with *$s$ energy sources* — is a
  condition on the **instance**, and it belongs to the obligation, not to the
  model.

---

## 3. Notes for the main session

* **Count.** `Claims.energy_distribution_amoebots` contains **2** obligations —
  2 results — and **0** open questions; the lower bound and the optimality
  record are stated as text only (rows 3 and 4 above), because the bound
  `\Omega(n/s)` mentions a quantity the model does not have.
* **The module is not imported by `MobilityMatters.lean`** (that file is not this
  worker's to edit), so the progress page will show the goal file as *written*
  but not yet *in the library*.
* **The next step for this family** is the model layer: one
  `MobilityMatters/Survey/EnergyDistributionAmoebots/Unfair.lean` with
  `model_unfair : Formalization.Model`,
  `assumptions := Claims.energy_distribution_amoebots.assumptions_unfair`, and the
  `Solves` predicate reading the goal of this file.  The **unfair adversary**
  itself — the one that may starve a particle for many rounds, and that
  [Weber2023Energy] composes with — has to be part of that model.

[Daymude2021Energy]: https://arxiv.org/abs/2007.04377
[Weber2023Energy]: https://arxiv.org/abs/2309.04898

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Daymude2021Energy_unfair_0` | `unfair` | The survey records energy distribution amoebots [Daymude2021Energy] with $O(n)$ time. | PROVED (`RowsUnfairEnergySharing.obligation_Daymude2021Energy_unfair_0_at_model_proved`) — hub task 7088, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the energy layer `EnergySharing.model_energySharing`, one class of instances for each capacity and transfer rate with `0 < α ≤ κ`; the constant depends on `κ/α` (one constant for all is impossible, `EnergySharing.not_Daymude2021Energy_unfair_0_every_ratio`); the fair order of the source (p. 4), not an unfair adversary; the recharge argument is ours, in place of Lemmas 3, 5, 6. Earlier, on the generated model, over every instance: REFUTED IN THE MODEL — 9 Dec 2026 (hub task 939, Lean e8c73e9e0): `RowsUnfairRemaining.obligation_Daymude2021Energy_unfair_0_refuted`, witness `noSourceInstance` (no source, cost 1) is admitted because the family input lacks `s ≥ 1`; model-fidelity finding, not a source error (generator fix owed). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Weber2023Energy_unfair_1` | `unfair` | The survey records energy distribution amoebots [Weber2023Energy] with $O(n^2\,T_A(n))$ time. | REFUTED IN THE MODEL — 9 Dec 2026 (hub task 939, Lean e8c73e9e0): `RowsUnfairRemaining.obligation_Weber2023Energy_unfair_1_refuted`, witness `noSourceInstance` (no source, cost 1) is admitted because the family input lacks `s ≥ 1`; model-fidelity finding, not a source error (generator fix owed). Earlier: STATED ONLY — no proof found for the generated obligation. |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`); the number of particles is the team. The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([Daymude2021Energy], [Weber2023Energy]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_Daymude2021Energy_unfair_0` | `ClaimTOn`, one class for each `(κ, α)` | every admitted team (`Bound.finite`) | PROVED (`RowsUnfairEnergySharing.obligation_Daymude2021Energy_unfair_0_at_model_proved`) — hub task 7088, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the energy layer `EnergySharing.model_energySharing`, one class of instances for each capacity and transfer rate with `0 < α ≤ κ`; the constant depends on `κ/α` (one constant for all is impossible, `EnergySharing.not_Daymude2021Energy_unfair_0_every_ratio`); the fair order of the source (p. 4), not an unfair adversary; the recharge argument is ours, in place of Lemmas 3, 5, 6. Earlier, on the generated model, over every instance: REFUTED IN THE MODEL — 9 Dec 2026 (hub task 939; no-source artefact, generator fix owed) |
| `obligation_Weber2023Energy_unfair_1` | `ClaimT` | every admitted team (`Bound.finite`) | REFUTED IN THE MODEL — 9 Dec 2026 (hub task 939; no-source artefact, generator fix owed) |

## Implementation audit — 6 November 2026

Examined: `obligation_Daymude2021Energy_unfair_0`, `obligation_Weber2023Energy_unfair_1` are REFUTED IN THE MODEL (hub task 939, 9 Dec 2026) by the admitted no-source instance; the faithful rows wait for the input fix. Since 25 Dec 2026 the row of [Daymude2021Energy] Theorem 8 is read on the energy layer and PROVED there (hub tasks 7068, 7088).

Admission restricts the initial particle configuration, but not the sources or action cost. The specification requires every particle to act indefinitely and enforces energy conservation; instances without sources and with positive cost need explicit feasibility assumptions. The Weber time expression also loses T_A in the generated bound. No uniform solver is established.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

The particle engine permits expansion and contraction. Source and action feasibility and the missing time parameter remain open; no result is newly booked. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.

## Daymude2021Energy Theorem 9 (hub task 69, coordinator 2b, 8 Dec 2026)

| Source | Obligation | Status |
|---|---|---|
| [Daymude2021Energy], Theorem 9 (PDF p. 12) | `obligation_lb_Daymude2021Energy_unfair_0` | PROVED — uniform over `1 ≤ s ≤ n`, with time measured by the stress clause (hub task 6078, 22 Dec 2026: `RowsUnfair.obligation_lb_Daymude2021Energy_unfair_0`, `MobilityMatters/Survey/EnergyDistributionAmoebots/Rows/Unfair.lean`) |

The row is stated over the opt-in energy layer `Assemble/Matter/Energy.lean` (hub task 1179): per `(n, s)` worst case with one constant `C`, `SolvesIn` read as the stress clause of PDF p. 5. The paper's counting proof bounds the time until every battery is full at once; the stated bound is expected by the distance argument (sources `0, …, s - 1` on a line, order `n - 1, …, 0`, `C = 1/2`); hub task 6078 proved the row.
