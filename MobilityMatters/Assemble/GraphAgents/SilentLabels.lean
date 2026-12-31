module

public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabelsCore
public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# Silent sensing agents with genuine labels, and the label-seeded programs (15 Nov 2026)

Task #44 of the hub (step 2a, approved contract). Additive: no existing model, field or
declaration changes. The graph-agent models of the generator (`composeTCounted`, `composeU`) keep
`Model.labelSpace` and `Model.startDistance` at their junk default `0` and, under the default label
space `team`, bound the labels by the team. The silent-dispersion lower bounds
([Das2025SilentRing] Theorem 16, [Gorain2022Silent] Theorem 2.3) are in the size `L` of the
**label space**, which may exceed the team (`k − 1 ≤ L`, Gorain §1.3 p.3; `L ≥ k`, Das §2 p.2).
This file gives such a model:

* `labelledModel`: the composed model with the team in the instance (`Compose.composeU`), at the
  label space `any` (`anyLabels`: any distinct labels, as the sources allow), with the genuine
  label measures of `ArbitraryLabelsCore` (`labelSpace`: the largest label `L`; `minLabel`;
  `startDistance`: the largest distance between two start nodes, `0` exactly on the **rooted**
  starts, all agents on one node). Its memory is `composeU`'s: the **additional** bits, the
  identifier is not counted (the sources count additional bits, Gorain Theorem 2.2 p.33).
* `LabelSeeded`: the programs that read their label only in their **first** Compute (the label
  fixes the round-1 state; the program never returns to its initial state, and in every other
  state its Compute and its output do not depend on the labels of the view). This is the reading
  of the proof of [Gorain2022Silent] Theorem 2.3 (pp.33-34: pigeonhole on the states after
  round 1). In the engine a program may read its label in every round, and then `O(log log L)`
  bits suffice to address a bit of the label (Gorain's Algorithm 4 reads bit `j` in every
  phase); the memory lower bound is therefore stated on the seeded class only (coordinator
  approval of task #44, 15 Nov 2026).
* `seededModel`: `labelledModel` restricted to the label-seeded programs, as an `Algo` subtype
  (`Model.onPrograms`), not as a restriction of `admits` (which would make every `Ω` vacuous).

Sensing: the silent programs of the engine see the number of agents at their node in every
round (`Compose.Parts.uniformAdmissible`, `GraphUniformProgram.Silent`), which is finer than the
sources' "alone" and "the count increased / decreased" flags. A lower bound in this model is
therefore at least as strong as the sources' (more information to the algorithm); the engine is
not changed.

| item | Lean | status |
|---|---|---|
| label space `L`, rooted start | `labelledModel` (`labelSpace`, `startDistance`) | DEFINED |
| label-seeded programs | `LabelSeeded`, `seededModel` | DEFINED |
| relation to the counted model | `labelledModel_solves`, `labelledModel_time`, `composeTCounted_bits_eq` | PROVED |
| labels in `[0, L]`; `k ≤ L + 1` for distinct labels | `label_lt_labelSpace_succ`, `team_le_labelSpace_succ` | PROVED |
| start distance: each pair below it; `0` forces one start node on a connected graph | `dist_le_startDistance`, `start_eq_of_startDistance_eq_zero` | PROVED |
| a label-seeded admissible program (non-vacuity of the seeded class) | `seedProgram`, `seedProgram_labelSeeded`, `seedProgram_admissible` | PROVED |

**No identifier charge on these models** (hub task #381, Step-1 contract approved by the
coordinator on 2 Dec 2026). The memory of `labelledModel` and `seededModel` is the **additional**
bits: [Gorain2022Silent] Theorem 2.2 (p.33) bounds the additional memory, and Theorem 2.3
(pp.33-34) and the ruling of task #44 put the `Ω(log L)` claim on the label-seeded programs, the
fixed identifier excluded. Charging `⌈log₂ (L + 1)⌉` bits for the identifier would make that lower
bound hold by definition. The charge `labelCharge` stays on the counted models of the generator
(`composeTCounted`) only, and no global label-range model (`LabelRange.lean`) is added. The label
range of the sources (ids in `[0, L]`, `k − 1 ≤ L`, Gorain §1.3 p.3; Das §2 pp.2-3) is the
instance measure `labelSpace` (the largest label, the least such `L`); it is not given to the
programs.
-/

namespace MobilityMatters.Assemble.GraphAgents.SilentLabels

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

noncomputable section

/-- The axes with the label space `any`: any distinct labels, the identifier not counted. -/
def anyLabels (axes : GraphAgentAxes) : GraphAgentAxes := { axes with labelSpace := .any }

/-- **The labelled model**: the composed model with the team in the instance at the label space
`any`, with the genuine label space `L`, smallest label and initial distance of the instance. -/
def labelledModel (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    Model :=
  { composeU (anyLabels axes) goal epochs X with
    labelSpace := GraphAgentsArbitraryLabels.labelSpace
    minLabel := GraphAgentsArbitraryLabels.minLabel
    startDistance := GraphAgentsArbitraryLabels.startDistance }

/-- **A label-seeded program**: it never re-enters its initial state, and outside the initial
state its Compute (up to the label of the new light, which the engine resets, `computeFixed`) and
its output do not depend on the labels of the view. The label is read in the first Compute only,
and what the program keeps of it afterwards is in its counted memory (state, data, register). -/
def LabelSeeded (u : GraphUniformProgram) : Prop :=
  (∀ D s v, (u.compute D s v).1 ≠ u.init) ∧
    (∀ D s v, s ≠ u.init →
      (u.compute D s v).1 = (u.compute D s (u.eraseView D v)).1 ∧
        eraseLabelLight (u.compute D s v).2.1 =
          eraseLabelLight (u.compute D s (u.eraseView D v)).2.1 ∧
        (u.compute D s v).2.2 = (u.compute D s (u.eraseView D v)).2.2) ∧
    (∀ D s v, s ≠ u.init → (u.output D).produce s v = (u.output D).produce s (u.eraseView D v))

/-- **The label-seeded model**: the labelled model with only the label-seeded programs (an `Algo`
subtype, `Model.onPrograms`); `startDistance`, which `onPrograms` does not carry, is set again. -/
def seededModel (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    Model :=
  { (labelledModel axes goal epochs X).onPrograms
      (fun u : {u : GraphUniformProgram // X.uniformAdmissible u} => LabelSeeded u.1) with
    startDistance := GraphAgentsArbitraryLabels.startDistance }

variable (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts)

/-! ## What the models are -/

theorem labelledModel_assumptions :
    (labelledModel axes goal epochs X).assumptions = axesToAssumptions (anyLabels axes) goal := rfl

theorem labelledModel_labelSpace (w : GraphAgentInstance) :
    (labelledModel axes goal epochs X).labelSpace w = GraphAgentsArbitraryLabels.labelSpace w := rfl

theorem labelledModel_startDistance (w : GraphAgentInstance) :
    (labelledModel axes goal epochs X).startDistance w =
      GraphAgentsArbitraryLabels.startDistance w := rfl

theorem labelledModel_teamAt (u : (labelledModel axes goal epochs X).Algo)
    (w : (labelledModel axes goal epochs X).World) :
    (labelledModel axes goal epochs X).teamAt u w = (labelledModel axes goal epochs X).team w := rfl

theorem seededModel_assumptions :
    (seededModel axes goal epochs X).assumptions = (labelledModel axes goal epochs X).assumptions :=
  rfl

theorem seededModel_labelSpace (w : GraphAgentInstance) :
    (seededModel axes goal epochs X).labelSpace w = GraphAgentsArbitraryLabels.labelSpace w := rfl

theorem seededModel_startDistance (w : GraphAgentInstance) :
    (seededModel axes goal epochs X).startDistance w =
      GraphAgentsArbitraryLabels.startDistance w := rfl

theorem seededModel_teamAt (u : (seededModel axes goal epochs X).Algo)
    (w : (seededModel axes goal epochs X).World) :
    (seededModel axes goal epochs X).teamAt u w = (seededModel axes goal epochs X).team w := rfl

/-- The seeded model's memory is the labelled model's (the additional bits). -/
theorem seededModel_bits (u : (seededModel axes goal epochs X).Algo) (w : GraphAgentInstance) :
    (seededModel axes goal epochs X).bits u w = (labelledModel axes goal epochs X).bits u.1 w := rfl

theorem seededModel_solves (u : (seededModel axes goal epochs X).Algo) (w : GraphAgentInstance) :
    (seededModel axes goal epochs X).Solves u w ↔ (labelledModel axes goal epochs X).Solves u.1 w :=
  Iff.rfl

theorem seededModel_admits (u : (seededModel axes goal epochs X).Algo) (w : GraphAgentInstance) :
    (seededModel axes goal epochs X).admits u w ↔ (labelledModel axes goal epochs X).admits u.1 w :=
  Iff.rfl

/-! ## The relation to the counted model of the generator (`composeTCounted`)

Same instances, same programs, same goal and time; the labelled model admits every instance the
counted model admits (its label space `any` is the weakest); its memory is the counted model's
without the charge of the identifier (`labelCharge`). -/

theorem labelledModel_algo :
    (labelledModel axes goal epochs X).Algo = (composeTCounted axes goal epochs X).Algo := rfl

theorem labelledModel_solves (u : (composeTCounted axes goal epochs X).Algo)
    (w : GraphAgentInstance) :
    (labelledModel axes goal epochs X).Solves u w ↔ (composeTCounted axes goal epochs X).Solves u w :=
  Iff.rfl

theorem labelledModel_time (u : (composeTCounted axes goal epochs X).Algo)
    (w : GraphAgentInstance) :
    (labelledModel axes goal epochs X).time u w = (composeTCounted axes goal epochs X).time u w :=
  rfl

theorem labelledModel_timeBounded (u : (composeTCounted axes goal epochs X).Algo)
    (w : GraphAgentInstance) :
    (labelledModel axes goal epochs X).timeBounded u w ↔
      (composeTCounted axes goal epochs X).timeBounded u w :=
  Iff.rfl

/-- The counted model's memory is the labelled model's plus the identifier's charge. -/
theorem composeTCounted_bits_eq (u : (composeTCounted axes goal epochs X).Algo)
    (w : GraphAgentInstance) :
    (composeTCounted axes goal epochs X).bits u w =
      (labelledModel axes goal epochs X).bits u w + labelCharge u.1 w :=
  rfl

/-- **Every instance the counted model admits, the labelled model admits.** -/
theorem labelledModel_admits_of (u : (composeTCounted axes goal epochs X).Algo)
    (w : GraphAgentInstance) (h : (composeTCounted axes goal epochs X).admits u w) :
    (labelledModel axes goal epochs X).admits u w := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ := h2
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, trivial⟩

/-! ## The label range and the start distance (hub task #381)

The labels of an instance lie in `[0, L]` for `L = labelSpace`; distinct labels force
`k − 1 ≤ L` (an injection into `Fin (L + 1)`, as Gorain §1.3 p.3 requires of its ids). Every pair
of start nodes is at most `startDistance` apart, so on a connected graph `startDistance = 0` holds
exactly on the rooted starts (the converse is `startDistance_rooted` of
`Survey/Dispersion/SilentLabelled.lean`). -/

/-- Every label is below `L + 1`. -/
theorem label_lt_labelSpace_succ (w : GraphAgentInstance) (i : Fin w.team) :
    w.labels i < GraphAgentsArbitraryLabels.labelSpace w + 1 :=
  Nat.lt_succ_of_le (GraphAgentsArbitraryLabels.label_le_space w i)

/-- **Distinct labels: `k ≤ L + 1`** (that is, `k − 1 ≤ L`). -/
theorem team_le_labelSpace_succ (w : GraphAgentInstance) (h : Function.Injective w.labels) :
    w.team ≤ GraphAgentsArbitraryLabels.labelSpace w + 1 := by
  have := Fintype.card_le_of_injective
    (fun i : Fin w.team => (⟨w.labels i, label_lt_labelSpace_succ w i⟩ :
      Fin (GraphAgentsArbitraryLabels.labelSpace w + 1)))
    (fun a b hab => h (congrArg Fin.val hab))
  simpa using this

/-- Every pair of start nodes is at most `startDistance` apart. -/
theorem dist_le_startDistance (w : GraphAgentInstance) (i j : Fin w.team) :
    w.H.dist (w.start i) (w.start j) ≤ GraphAgentsArbitraryLabels.startDistance w :=
  Finset.le_sup (f := fun ij : Fin w.team × Fin w.team => w.H.dist (w.start ij.1) (w.start ij.2))
    (Finset.mem_univ (i, j))

/-- **`startDistance = 0` is a rooted start** on a connected graph. -/
theorem start_eq_of_startDistance_eq_zero (w : GraphAgentInstance) (hc : w.H.Connected)
    (h0 : GraphAgentsArbitraryLabels.startDistance w = 0) (i j : Fin w.team) :
    w.start i = w.start j := by
  have := dist_le_startDistance w i j
  exact hc.dist_eq_zero_iff.mp (by omega)

/-! ## A label-seeded program (non-vacuity of the seeded class)

`seedProgram` leaves its initial state `0` in its first Compute for the state `1` and stays there;
it keeps its light, never moves and outputs nothing. It is silent (admissible for every parts) and
label-seeded. It does not solve dispersion: it only shows that the seeded model has programs. -/

/-- The seed-then-idle program: state `0` once, then state `1` for ever; it stays. -/
def seedProgram : GraphUniformProgram where
  states := 2
  hstates := by decide
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ _ v => (1, v.own, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

theorem seedProgram_silent : seedProgram.Silent := fun _ _ _ => rfl

theorem seedProgram_labelSeeded : LabelSeeded seedProgram :=
  ⟨fun _ _ _ => show (1 : Fin 2) ≠ 0 by decide, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ _ _ => rfl⟩

theorem seedProgram_admissible : X.uniformAdmissible seedProgram :=
  fun _ => seedProgram_silent

end

end MobilityMatters.Assemble.GraphAgents.SilentLabels
