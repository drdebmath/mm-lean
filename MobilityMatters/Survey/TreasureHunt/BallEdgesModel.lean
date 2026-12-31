module

public import MobilityMatters.Formalization.Framework.NatQuantity
public import MobilityMatters.Assemble.GraphAgents.TreasureQuantities
public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.Labelled
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.TreasureHunt.Goal

@[expose] public section

/-!
# The labelled treasure-hunt model with edge-volume quantities

New, additive module (APPROVAL #52 (2/2), 15 Nov 2026).  `model_labelled_ballEdges` is the
generated model `model_labelled` of the variant, unchanged (`model_labelled_ballEdges_toModel`, by
`rfl`), together with the quantity `"ballEdgesBelowRadius"`: on an instance `w`,
`ballEdges w (srcRadius w)`, the number `e(r, G)` of edges of the ball of radius `r` around the
source, `r` the radius of the graph from the source ([Bouchard2023Almost] §1.2, PDF p.2–3; see
`Assemble/GraphAgents/TreasureQuantities.lean`). The task #52 preview of
`obligation_lb_Bouchard2023Almost_labelled_0` uses this model.

Task #320 adds `model_labelled_ballEdgesLog` for [Bouchard2023Almost], Theorem 5.1.
The source permits any upper bound `d` with `dist(s,t) ≤ d`, `1 < d` and `d ≤ r`.
On admitted instances of source radius at least 2 the smallest such bound is
`max 2 (treasureDist w)`. This includes distance 0 and 1 with `d = 2`.

## The first-hit sibling (task #320, coordinator ruling of 25 Nov 2026, parked-320-25e)

The generated model's per-round goal is vacuous in time: the family reader
(`Assemble/GraphAgents/Assumptions/Family/TreasureHunt/Goal.lean`, `holdsAt`) ignores its round
and tests eventual reach, so every solver meets the time bound at round 0
(`labelled_time_eq_zero_of_solves`, #319, #320). The rows R1 ([Bouchard2023Almost] Theorem 5.1)
and R2 (Proposition 2.1, the #52 preview) are therefore read on `model_labelled_firstHit`, which
differs from `model_labelled` only in the per-round goal: first hit at round `r` (the first
hunter stands on the treasure at round `r`), not eventual reach. Admission and solving are
unchanged (`model_labelled_firstHit_admits_iff`, `model_labelled_firstHit_solves_iff`), and its
time bound is the source's cost read in rounds (`parts_labelled_firstHit_timeBound_iff`). This is a
declared interim: retire the sibling when the family reader is round-sensitive (#1364), carrying
the theorems over by an equality lemma. The agent's program uses an unbounded register
(`usesReg`), bounded on each instance; the paper's agent has unbounded memory.

| declaration | meaning | status |
|---|---|---|
| `model_labelled_ballEdges` | `model_labelled` with `q w = ballEdges w (srcRadius w)` | DEFINED |
| `model_labelled_ballEdges_toModel` | its model is `model_labelled` | PROVED (`rfl`) |
| `model_labelled_ballEdges_q` | its quantity is `e(r)` | PROVED (`rfl`) |
| `model_labelled_ballEdges_assumptions` | its assumptions are the variant's | PROVED |
| `treasureDist` | distance from the source to the treasure | DEFINED |
| `model_labelled_ballEdgesLog` | `model_labelled` with `q w = e(d) log₂ d`, `d = max 2 (treasureDist w)` | DEFINED |
| `model_labelled_ballEdgesLog_toModel`, `model_labelled_ballEdgesLog_q`, `model_labelled_ballEdgesLog_assumptions` | model, quantity and assumptions of the sibling | PROVED |
| `labelled_time_eq_zero_of_solves` | the defect: every solver of `model_labelled` has time 0 | PROVED |
| `parts_labelled_firstHit`, `model_labelled_firstHit` | the first-hit sibling | DEFINED |
| `model_labelled_firstHit_admits_iff`, `model_labelled_firstHit_solves_iff` | admission and solving unchanged | PROVED |
| `parts_labelled_firstHit_timeBound_iff` | time bound `t` iff the hunter is at the treasure at some `r ≤ execDelay e + t` | PROVED |
| `model_labelled_firstHit_ballEdges`, `model_labelled_firstHit_ballEdgesLog` | the first-hit sibling with `e(r)`, resp. `e(d) log₂ d` | DEFINED |
| `model_labelled_firstHit_ballEdges_q`, `model_labelled_firstHit_ballEdgesLog_q`, `..._assumptions` | their quantities and assumptions | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- **The model of `treasure-hunt/labelled` with the edge volume of the ball of radius `r`**
(task #52): `model_labelled`, and on each instance the quantity
`ballEdges w (srcRadius w)` = `e(r, G)` of [Bouchard2023Almost] (§1.2, PDF p.3). -/
noncomputable def model_labelled_ballEdges : Model.WithNat "ballEdgesBelowRadius" :=
  { model_labelled with q := fun w => ballEdges w (srcRadius w) }

/-- The underlying model is the variant's generated model, unchanged. -/
theorem model_labelled_ballEdges_toModel :
    model_labelled_ballEdges.toModel = model_labelled := rfl

/-- The quantity is the edge volume of the ball of radius `srcRadius w` around the source. -/
theorem model_labelled_ballEdges_q (w : GraphAgentInstance) :
    model_labelled_ballEdges.q w = ballEdges w (srcRadius w) := rfl

/-- The assumptions are the variant's, as the survey records them. -/
theorem model_labelled_ballEdges_assumptions :
    model_labelled_ballEdges.assumptions = Claims.treasure_hunt.assumptions_labelled :=
  model_labelled_assumptions

/-- Distance from the first hunter's start to the treasure. `SimpleGraph.dist`
returns zero when the treasure is unreachable. Admitted labelled instances are
connected. -/
noncomputable def treasureDist (w : GraphAgentInstance) : ℕ :=
  w.H.dist (w.start ⟨0, w.hteam⟩) w.treasure

/-- The labelled model with `e(d) log₂ d`, where `d = max 2 (treasureDist w)`
([Bouchard2023Almost], Theorem 5.1). -/
noncomputable def model_labelled_ballEdgesLog : Model.WithNat "ballEdgesAtTreasureDistLog2" :=
  { model_labelled with
    q := fun w =>
      let d := max 2 (treasureDist w)
      ballEdges w d * Nat.log 2 d }

/-- The underlying model is the variant's generated model. -/
theorem model_labelled_ballEdgesLog_toModel :
    model_labelled_ballEdgesLog.toModel = model_labelled := rfl

/-- The time-bound quantity uses the smallest allowed distance upper bound. -/
theorem model_labelled_ballEdgesLog_q (w : GraphAgentInstance) :
    model_labelled_ballEdgesLog.q w =
      ballEdges w (max 2 (treasureDist w)) * Nat.log 2 (max 2 (treasureDist w)) := rfl

/-- The assumptions are the variant's, as the survey records them. -/
theorem model_labelled_ballEdgesLog_assumptions :
    model_labelled_ballEdgesLog.assumptions = Claims.treasure_hunt.assumptions_labelled :=
  model_labelled_assumptions

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- **The defect** (#319, #320): the family reader ignores its round, so every algorithm that
solves an instance of `model_labelled` has time `0` there. A time bound stated over
`model_labelled` is vacuous. -/
theorem labelled_time_eq_zero_of_solves (alg : model_labelled.Algo)
    (w : model_labelled.World) (hs : model_labelled.Solves alg w) :
    model_labelled.time alg w = 0 := by
  classical
  change parts_labelled.graphTask axes_labelled alg.1 w (fun e => treasureHuntRead e) at hs
  have hz : parts_labelled.TimeBound axes_labelled alg.1 w hs.1 0 := by
    intro e hsync hinit hok
    exact ⟨0, Nat.zero_le _, hs.2.2.2.2 hs.1 e hsync hinit hok⟩
  have hle : leastTime (parts_labelled.TimeBound axes_labelled alg.1 w) ≤ 0 := by
    unfold leastTime
    rw [dite_eq_left hs.1, dite_eq_left ⟨0, hz⟩]
    exact Nat.find_min' _ hz
  exact Nat.eq_zero_of_le_zero hle

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The parts of `model_labelled` with a round-sensitive per-round goal: at round `r` the first
hunter stands on the treasure. Everything else is `parts_labelled`. -/
noncomputable def parts_labelled_firstHit : Parts :=
  { parts_labelled with
    goal := { parts_labelled.goal with
      holdsAt := fun _ _ _ {a} {w} e r =>
        agentPosition e r ⟨0, a.program.hagents⟩ = w.treasure } }

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- **The first-hit sibling of `model_labelled`** (task #320, interim until #1364): the same
axes, family goal and parts, except the per-round goal. -/
noncomputable def model_labelled_firstHit : Model :=
  compose axes_labelled familyGoal false parts_labelled_firstHit

/-- Admission is unchanged. -/
theorem model_labelled_firstHit_admits_iff (alg : model_labelled.Algo) (w : GraphAgentInstance) :
    model_labelled_firstHit.admits alg w ↔ model_labelled.admits alg w := Iff.rfl

/-- Solving (eventual reach of the treasure) is unchanged. -/
theorem model_labelled_firstHit_solves_iff (alg : model_labelled.Algo) (w : GraphAgentInstance) :
    model_labelled_firstHit.Solves alg w ↔ model_labelled.Solves alg w := Iff.rfl

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The time bound of the sibling is first arrival: on every admitted execution the first hunter
is at the treasure at some round `r ≤ execDelay e + t`. -/
theorem parts_labelled_firstHit_timeBound_iff (alg : model_labelled.Algo) (w : GraphAgentInstance)
    (h : alg.1.program.agents = w.team) (t : ℕ) :
    parts_labelled_firstHit.TimeBound axes_labelled alg.1 w h t ↔
    ∀ e : GraphAgentExecution alg.1 w,
      parts_labelled.timing.predicate e.sched →
      e.conf 0 = parts_labelled.initialConf w alg.1.program h →
      parts_labelled.execOk axes_labelled w h e →
      ∃ r ≤ execDelay e + t, agentPosition e r ⟨0, alg.1.program.hagents⟩ = w.treasure :=
  Iff.rfl

/-- The first-hit sibling with `e(r)` = `ballEdges w (srcRadius w)` (R2, the #52 preview). -/
noncomputable def model_labelled_firstHit_ballEdges : Model.WithNat "ballEdgesBelowRadius" :=
  { model_labelled_firstHit with q := fun w => ballEdges w (srcRadius w) }

/-- The underlying model is the first-hit sibling. -/
theorem model_labelled_firstHit_ballEdges_toModel :
    model_labelled_firstHit_ballEdges.toModel = model_labelled_firstHit := rfl

/-- The quantity is the edge volume of the ball of radius `srcRadius w`. -/
theorem model_labelled_firstHit_ballEdges_q (w : GraphAgentInstance) :
    model_labelled_firstHit_ballEdges.q w = ballEdges w (srcRadius w) := rfl

/-- The assumptions are the variant's. -/
theorem model_labelled_firstHit_ballEdges_assumptions :
    model_labelled_firstHit_ballEdges.assumptions = Claims.treasure_hunt.assumptions_labelled :=
  model_labelled_assumptions

/-- The first-hit sibling with `e(d) log₂ d`, `d = max 2 (treasureDist w)` (R1,
[Bouchard2023Almost] Theorem 5.1). -/
noncomputable def model_labelled_firstHit_ballEdgesLog :
    Model.WithNat "ballEdgesAtTreasureDistLog2" :=
  { model_labelled_firstHit with
    q := fun w =>
      let d := max 2 (treasureDist w)
      ballEdges w d * Nat.log 2 d }

/-- The underlying model is the first-hit sibling. -/
theorem model_labelled_firstHit_ballEdgesLog_toModel :
    model_labelled_firstHit_ballEdgesLog.toModel = model_labelled_firstHit := rfl

/-- The quantity uses the smallest allowed distance upper bound. -/
theorem model_labelled_firstHit_ballEdgesLog_q (w : GraphAgentInstance) :
    model_labelled_firstHit_ballEdgesLog.q w =
      ballEdges w (max 2 (treasureDist w)) * Nat.log 2 (max 2 (treasureDist w)) := rfl

/-- The assumptions are the variant's. -/
theorem model_labelled_firstHit_ballEdgesLog_assumptions :
    model_labelled_firstHit_ballEdgesLog.assumptions = Claims.treasure_hunt.assumptions_labelled :=
  model_labelled_assumptions

end MobilityMatters.Survey.TreasureHunt.Models
