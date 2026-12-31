module

public import MobilityMatters.Assemble.GraphAgents.SilentLabels
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Dispersion.Models.Silent
public import MobilityMatters.Survey.Dispersion.Models.SilentRing

@[expose] public section

/-!
# The labelled and label-seeded models of `dispersion/silent` and `dispersion/silent_ring`
(task #44, step 2a, 15 Nov 2026)

Additive models for the label-space and additional-memory entries of the two silent variants
(coordinator approval of task #44). The generated models `model_silent` and `model_silent_ring`
are not changed. Built with `Assemble/GraphAgents/SilentLabels.lean` from the variants' own axes
and parts:

* `model_silent_labelled`, `model_silent_ring_labelled`: label space `any`, genuine `labelSpace`
  (`L`, the largest label) and `startDistance` (`0` on the rooted starts); all programs. Time
  lower bound of [Das2025SilentRing] Theorem 16 (p.23).
* `model_silent_seeded`: the label-seeded programs only (`LabelSeeded`, an `Algo` subtype); memory
  = additional bits. [Gorain2022Silent] Theorem 2.3 (pp.33-34) and Theorem 2.2 (p.33).

Relation to the generated models (PROVED, by `rfl` where possible): same assumptions, programs,
goal and time; every instance the generated model admits is admitted; the generated model's memory
is the labelled model's plus the identifier's charge `labelCharge`.

Non-vacuity (PROVED): for every `L`, a rooted instance of two agents with label space at least `L`
on which every program is admitted (the two-node path for `silent`, the ring `C_3` for
`silent_ring`). Not formalised: a solver in the seeded class (`Model.ProgramsMet`), and instances
of the class `L < k` with large degree used by the `Ω(log Δ)` conjunct.

Migration (task 89): off the legacy engine; the port graphs of the pairs are the copies in
`Assemble/GraphAgents/ComposeFacts.lean` (token for token the legacy ones), and the graph-size
facts are its `countable_ok`.

| item | Lean | status |
|---|---|---|
| models | `model_silent_labelled`, `model_silent_seeded`, `model_silent_ring_labelled` | DEFINED |
| relation | `model_silent_labelled_solves`, `…_time`, `model_silent_bits_eq`, `…_admits_of` (and ring) | PROVED |
| non-vacuity | `model_silent_labelled_rooted_pair`, `model_silent_seeded_rooted_pair`, `model_silent_ring_labelled_rooted_pair` | PROVED |
| label range (#381): `k ≤ L + 1` on admitted instances | `model_silent_labelled_team_le`, `model_silent_seeded_team_le`, `model_silent_ring_labelled_team_le` | PROVED |
| rooted class (#381): `startDistance = 0` iff one start node, on admitted instances | `model_silent_labelled_rooted_iff`, `model_silent_ring_labelled_rooted_iff` | PROVED |
| class witnesses (#381): an explicit admissible program and an admitted instance of each class of the new rows | `model_silent_labelled_rooted_inhabited`, `model_silent_labelled_rooted_start_inhabited`, `model_silent_labelled_rooted_two_inhabited`, `model_silent_ring_labelled_rooted_inhabited`, `model_silent_ring_labelled_rooted_two_inhabited`, `model_silent_seeded_rooted_two_inhabited` | PROVED |

Hub task #381 (Step 2, contract approved 2 Dec 2026): the rows that read the label range `L` are
to be stated over these models, not over `model_silent` / `model_silent_ring`, which stay as they
are (the accepted S-R1 of task #422, labels `[0, k)` and counted memory, keeps its model, its pin
and its proof). The witnesses use `seedProgram` (`Assemble/GraphAgents/SilentLabels.lean`), which
is silent and label-seeded, on the rooted pairs below; they show that each class is inhabited by
an admitted instance, not that the program solves it.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble
open MobilityMatters.Assemble.GraphAgents.SilentLabels

noncomputable section

/-! ## The models -/

/-- **The labelled model of the variant `silent`** (task #44): the variant's axes and parts, with
the label space `any` and the genuine label space `L` and initial distance of the instance. The
time lower bound of [Das2025SilentRing] Theorem 16 (p.23) is stated over it. -/
def model_silent_labelled : Model :=
  labelledModel axes_silent familyGoal false parts_silent

/-- **The label-seeded model of the variant `silent`** (task #44): `model_silent_labelled` with
only the label-seeded programs (`LabelSeeded`). The memory statements of [Gorain2022Silent]
(Theorem 2.3 pp.33-34, Theorem 2.2 p.33) are stated over it; its memory is the additional bits. -/
def model_silent_seeded : Model :=
  seededModel axes_silent familyGoal false parts_silent

/-- **The labelled model of the variant `silent_ring`** (task #44). The time lower bound of
[Das2025SilentRing] Theorem 16 (p.23) is stated over it. -/
def model_silent_ring_labelled : Model :=
  labelledModel axes_silent_ring familyGoal false parts_silent_ring

/-! ## The relation to the variants' models (`model_silent`, `model_silent_ring`) -/

theorem model_silent_labelled_assumptions :
    model_silent_labelled.assumptions = model_silent.assumptions := rfl

theorem model_silent_seeded_assumptions :
    model_silent_seeded.assumptions = model_silent.assumptions := rfl

theorem model_silent_ring_labelled_assumptions :
    model_silent_ring_labelled.assumptions = model_silent_ring.assumptions := rfl

theorem model_silent_labelled_algo : model_silent_labelled.Algo = model_silent.Algo := rfl

theorem model_silent_ring_labelled_algo :
    model_silent_ring_labelled.Algo = model_silent_ring.Algo := rfl

/-- Same goal: the labelled model solves exactly what `model_silent` solves. -/
theorem model_silent_labelled_solves (u : model_silent.Algo) (w : GraphAgentInstance) :
    model_silent_labelled.Solves u w ↔ model_silent.Solves u w := Iff.rfl

/-- Same time. -/
theorem model_silent_labelled_time (u : model_silent.Algo) (w : GraphAgentInstance) :
    model_silent_labelled.time u w = model_silent.time u w := rfl

/-- `model_silent` charges the identifier (`labelCharge`); the labelled model counts the
additional bits only. -/
theorem model_silent_bits_eq (u : model_silent.Algo) (w : GraphAgentInstance) :
    model_silent.bits u w = model_silent_labelled.bits u w + labelCharge u.1 w := rfl

/-- Every instance `model_silent` admits, the labelled model admits. -/
theorem model_silent_labelled_admits_of (u : model_silent.Algo) (w : GraphAgentInstance)
    (h : model_silent.admits u w) : model_silent_labelled.admits u w :=
  labelledModel_admits_of axes_silent familyGoal false parts_silent u w h

theorem model_silent_ring_labelled_solves (u : model_silent_ring.Algo) (w : GraphAgentInstance) :
    model_silent_ring_labelled.Solves u w ↔ model_silent_ring.Solves u w := Iff.rfl

theorem model_silent_ring_labelled_time (u : model_silent_ring.Algo) (w : GraphAgentInstance) :
    model_silent_ring_labelled.time u w = model_silent_ring.time u w := rfl

theorem model_silent_ring_bits_eq (u : model_silent_ring.Algo) (w : GraphAgentInstance) :
    model_silent_ring.bits u w = model_silent_ring_labelled.bits u w + labelCharge u.1 w := rfl

theorem model_silent_ring_labelled_admits_of (u : model_silent_ring.Algo)
    (w : GraphAgentInstance) (h : model_silent_ring.admits u w) :
    model_silent_ring_labelled.admits u w :=
  labelledModel_admits_of axes_silent_ring familyGoal false parts_silent_ring u w h

/-! ## Non-vacuity: rooted pairs with every label space

For every `L`, two agents with the labels `0` and `L + 1` on one node of the two-node path (for
`silent`) and of the ring `C_3` (for `silent_ring`). Every program is admitted on them, so the
classes "rooted" and "rooted with a team of at most two" of the statements have instances with
an arbitrarily large label space. -/

/-- The labels `0` and `L + 1` of a pair. -/
def pairLabels (L : ℕ) : Fin 2 → ℕ := fun i => if i.val = 0 then 0 else L + 1

theorem pairLabels_injective (L : ℕ) : Function.Injective (pairLabels L) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [pairLabels]

/-- Two agents labelled `0` and `L + 1` on the node `0` of the two-node path. -/
def rootedPathPair (L : ℕ) : GraphAgentInstance where
  n := 2
  D := 1
  G := ComposeFacts.twoPathPortGraph
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 2
  hteam := by decide
  start := fun _ => 0
  labels := pairLabels L
  blackHole := 0
  goodCount := 2
  hgoodCount := by decide
  weights := fun _ => 0
  treasure := 0
  labelBound := L + 1

/-- Two agents labelled `0` and `L + 1` on the node `0` of the ring `C_3`. -/
def rootedRingPair (L : ℕ) : GraphAgentInstance where
  n := 3
  D := 2
  G := ComposeFacts.ring3PortGraph
  H := SimpleGraph.cycleGraph 3
  hAdj := inferInstance
  compat := by decide
  team := 2
  hteam := by decide
  start := fun _ => 0
  labels := pairLabels L
  blackHole := 0
  goodCount := 2
  hgoodCount := by decide
  weights := fun _ => 0
  treasure := 0
  labelBound := L + 1

theorem pairLabels_lt (L : ℕ) (i : Fin 2) : pairLabels L i < 2 + (L + 1) := by
  unfold pairLabels; split_ifs <;> omega

theorem labelSpace_pair_ge {w : GraphAgentInstance} (L : ℕ) (h2 : w.team = 2)
    (hl : ∀ i : Fin w.team, i.val = 1 → w.labels i = L + 1) :
    L ≤ GraphAgentsArbitraryLabels.labelSpace w := by
  have := GraphAgentsArbitraryLabels.label_le_space w ⟨1, by omega⟩
  rw [hl _ rfl] at this
  omega

theorem startDistance_rooted (w : GraphAgentInstance) (h : ∀ i j, w.start i = w.start j) :
    GraphAgentsArbitraryLabels.startDistance w = 0 := by
  unfold GraphAgentsArbitraryLabels.startDistance
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro ij _
  rw [h ij.1 ij.2]
  simp

theorem model_silent_labelled_admits_rootedPathPair (L : ℕ) (u : model_silent_labelled.Algo) :
    model_silent_labelled.admits u (rootedPathPair L) := by
  refine ⟨rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨(show 1 ≤ 2 by norm_num), le_refl _⟩
  · exact pairLabels_injective L
  · exact pairLabels_lt L
  · exact ⟨(show 1 ≤ 2 by norm_num), le_rfl, fun _ => rfl⟩
  · trivial
  · show (⊤ : SimpleGraph (Fin 2)).Connected
    exact SimpleGraph.connected_top
  · intro _
    show (⊤ : SimpleGraph (Fin 2)).Connected
    exact SimpleGraph.connected_top
  · intro _ u v huv; exact huv.symm
  · exact (show 1 ≤ 2 by norm_num)
  · exact ComposeFacts.countable_ok (rootedPathPair L)
  · rfl

theorem model_silent_ring_labelled_admits_rootedRingPair (L : ℕ)
    (u : model_silent_ring_labelled.Algo) :
    model_silent_ring_labelled.admits u (rootedRingPair L) := by
  refine ⟨rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨(show 1 ≤ 2 by norm_num), show 2 ≤ 3 by norm_num⟩
  · exact pairLabels_injective L
  · exact pairLabels_lt L
  · exact ⟨(show 1 ≤ 2 by norm_num), le_rfl, fun _ => rfl⟩
  · trivial
  · exact Graphs.cycleGraph_isRing (by decide)
  · intro _
    show (SimpleGraph.cycleGraph 3).Connected
    exact Graphs.cycleGraph_connected_of_three (by decide)
  · intro _ u v huv; exact huv.symm
  · exact (show 1 ≤ 2 by norm_num)
  · exact ComposeFacts.countable_ok (rootedRingPair L)
  · rfl

/-- **Non-vacuity (`silent`, labelled)**: for every `L`, a rooted instance of two agents, with
label space at least `L`, that every program is admitted on. -/
theorem model_silent_labelled_rooted_pair (L : ℕ) :
    ∃ w, (∀ u, model_silent_labelled.admits u w) ∧ model_silent_labelled.team w = 2 ∧
      model_silent_labelled.startDistance w = 0 ∧ L ≤ model_silent_labelled.labelSpace w :=
  ⟨rootedPathPair L, fun u => model_silent_labelled_admits_rootedPathPair L u, rfl,
    startDistance_rooted (rootedPathPair L) (fun _ _ => rfl),
    labelSpace_pair_ge L rfl (fun i hi => by simp [rootedPathPair, pairLabels, hi])⟩

/-- **Non-vacuity (`silent`, seeded)**: the same instances, for the seeded model. -/
theorem model_silent_seeded_rooted_pair (L : ℕ) :
    ∃ w, (∀ u, model_silent_seeded.admits u w) ∧ model_silent_seeded.team w = 2 ∧
      model_silent_seeded.startDistance w = 0 ∧ L ≤ model_silent_seeded.labelSpace w :=
  ⟨rootedPathPair L, fun u => model_silent_labelled_admits_rootedPathPair L u.1, rfl,
    startDistance_rooted (rootedPathPair L) (fun _ _ => rfl),
    labelSpace_pair_ge L rfl (fun i hi => by simp [rootedPathPair, pairLabels, hi])⟩

/-- **Non-vacuity (`silent_ring`, labelled)**: for every `L`, a rooted instance of two agents on
a ring, with label space at least `L`, that every program is admitted on. -/
theorem model_silent_ring_labelled_rooted_pair (L : ℕ) :
    ∃ w, (∀ u, model_silent_ring_labelled.admits u w) ∧ model_silent_ring_labelled.team w = 2 ∧
      model_silent_ring_labelled.startDistance w = 0 ∧
        L ≤ model_silent_ring_labelled.labelSpace w :=
  ⟨rootedRingPair L, fun u => model_silent_ring_labelled_admits_rootedRingPair L u, rfl,
    startDistance_rooted (rootedRingPair L) (fun _ _ => rfl),
    labelSpace_pair_ge L rfl (fun i hi => by simp [rootedRingPair, pairLabels, hi])⟩

/-! ## The label range and the rooted class on admitted instances (hub task #381) -/

/-- On an admitted instance of `model_silent_labelled` the labels are distinct, so `k ≤ L + 1`. -/
theorem model_silent_labelled_team_le (u : model_silent_labelled.Algo) (w : GraphAgentInstance)
    (h : model_silent_labelled.admits u w) :
    model_silent_labelled.team w ≤ model_silent_labelled.labelSpace w + 1 := by
  obtain ⟨-, -, hi, -⟩ := h
  show w.team ≤ _
  exact team_le_labelSpace_succ w hi

theorem model_silent_seeded_team_le (u : model_silent_seeded.Algo) (w : GraphAgentInstance)
    (h : model_silent_seeded.admits u w) :
    model_silent_seeded.team w ≤ model_silent_seeded.labelSpace w + 1 :=
  model_silent_labelled_team_le u.1 w h

theorem model_silent_ring_labelled_team_le (u : model_silent_ring_labelled.Algo)
    (w : GraphAgentInstance) (h : model_silent_ring_labelled.admits u w) :
    model_silent_ring_labelled.team w ≤ model_silent_ring_labelled.labelSpace w + 1 := by
  obtain ⟨-, -, hi, -⟩ := h
  show w.team ≤ _
  exact team_le_labelSpace_succ w hi

/-- On an admitted instance (a connected graph), `startDistance = 0` is the rooted start. -/
theorem model_silent_labelled_rooted_iff (u : model_silent_labelled.Algo) (w : GraphAgentInstance)
    (h : model_silent_labelled.admits u w) :
    model_silent_labelled.startDistance w = 0 ↔ ∀ i j, w.start i = w.start j := by
  obtain ⟨-, -, -, -, -, -, -, hc, -⟩ := h
  exact ⟨fun h0 i j => start_eq_of_startDistance_eq_zero w (hc trivial) h0 i j,
    startDistance_rooted w⟩

theorem model_silent_ring_labelled_rooted_iff (u : model_silent_ring_labelled.Algo)
    (w : GraphAgentInstance) (h : model_silent_ring_labelled.admits u w) :
    model_silent_ring_labelled.startDistance w = 0 ↔ ∀ i j, w.start i = w.start j := by
  obtain ⟨-, -, -, -, -, -, -, hc, -⟩ := h
  exact ⟨fun h0 i j => start_eq_of_startDistance_eq_zero w (hc trivial) h0 i j,
    startDistance_rooted w⟩

/-! ## Class witnesses with an explicit program (hub task #381) -/

/-- The rooted class of `model_silent_labelled` (S-R1, S-R2 `Ω(k)`) has an admitted instance. -/
theorem model_silent_labelled_rooted_inhabited :
    ∃ (alg : model_silent_labelled.Algo) (w : model_silent_labelled.World),
      model_silent_labelled.admits alg w ∧ model_silent_labelled.startDistance w = 0 :=
  ⟨⟨seedProgram, seedProgram_admissible _⟩, rootedPathPair 0,
    model_silent_labelled_admits_rootedPathPair 0 _,
    startDistance_rooted (rootedPathPair 0) (fun _ _ => rfl)⟩

/-- The rooted class of `model_silent_labelled` in the form of the generated
`<row>_at_model_inhabited` of the new S-R1 (class `Graphs.Rooted w.start`, `ROW_BINDINGS`). -/
theorem model_silent_labelled_rooted_start_inhabited :
    ∃ alg : model_silent_labelled.Algo, ∃ w : model_silent_labelled.World,
      model_silent_labelled.admits alg w ∧ (fun w => MobilityMatters.Graphs.Rooted w.start) w :=
  ⟨⟨seedProgram, seedProgram_admissible _⟩, rootedPathPair 0,
    model_silent_labelled_admits_rootedPathPair 0 _, fun _ _ => rfl⟩

/-- The rooted class with at most two agents of `model_silent_labelled` (S-R2 `Ω(log L)`). -/
theorem model_silent_labelled_rooted_two_inhabited :
    ∃ (alg : model_silent_labelled.Algo) (w : model_silent_labelled.World),
      model_silent_labelled.admits alg w ∧
        (model_silent_labelled.startDistance w = 0 ∧ model_silent_labelled.team w ≤ 2) :=
  ⟨⟨seedProgram, seedProgram_admissible _⟩, rootedPathPair 0,
    model_silent_labelled_admits_rootedPathPair 0 _,
    startDistance_rooted (rootedPathPair 0) (fun _ _ => rfl), le_rfl⟩

/-- The rooted class of `model_silent_ring_labelled` (R-R2 `Ω(k)`). -/
theorem model_silent_ring_labelled_rooted_inhabited :
    ∃ (alg : model_silent_ring_labelled.Algo) (w : model_silent_ring_labelled.World),
      model_silent_ring_labelled.admits alg w ∧ model_silent_ring_labelled.startDistance w = 0 :=
  ⟨⟨seedProgram, seedProgram_admissible _⟩, rootedRingPair 0,
    model_silent_ring_labelled_admits_rootedRingPair 0 _,
    startDistance_rooted (rootedRingPair 0) (fun _ _ => rfl)⟩

/-- The rooted class with at most two agents of `model_silent_ring_labelled` (R-R2 `Ω(log L)`). -/
theorem model_silent_ring_labelled_rooted_two_inhabited :
    ∃ (alg : model_silent_ring_labelled.Algo) (w : model_silent_ring_labelled.World),
      model_silent_ring_labelled.admits alg w ∧
        (model_silent_ring_labelled.startDistance w = 0 ∧ model_silent_ring_labelled.team w ≤ 2) :=
  ⟨⟨seedProgram, seedProgram_admissible _⟩, rootedRingPair 0,
    model_silent_ring_labelled_admits_rootedRingPair 0 _,
    startDistance_rooted (rootedRingPair 0) (fun _ _ => rfl), le_rfl⟩

/-- The rooted class with at most two agents of `model_silent_seeded` (S-R3 `Ω(log L)`), with the
label-seeded program `seedProgram`. -/
theorem model_silent_seeded_rooted_two_inhabited :
    ∃ (alg : model_silent_seeded.Algo) (w : model_silent_seeded.World),
      model_silent_seeded.admits alg w ∧
        (model_silent_seeded.startDistance w = 0 ∧ model_silent_seeded.team w ≤ 2) :=
  ⟨⟨⟨seedProgram, seedProgram_admissible _⟩, seedProgram_labelSeeded⟩, rootedPathPair 0,
    model_silent_labelled_admits_rootedPathPair 0 _,
    startDistance_rooted (rootedPathPair 0) (fun _ _ => rfl), le_rfl⟩

end

end MobilityMatters.Survey.Dispersion.Models
