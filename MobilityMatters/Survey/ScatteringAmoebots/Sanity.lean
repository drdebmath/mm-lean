module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.EventDriven

@[expose] public section

/-!
# Sanity facts on the model `model_event_driven` of `scattering-amoebots` (hub task 147)

After the engine patch of hub task 147 (connectivity `free`, shape `any`, the family input
`ContractedInit`), the model of the variant `event_driven` admits disconnected contracted starts
([Navarra2025Scattering] §4.1.2 p. 6: "any placement of n contracted particles over any n nodes";
Def. 2 p. 2) and its goal is neither empty nor trivial.  No survey row is proved here.

Since the coordinator's 2b of hub task 145 (29 Nov 2026) the model is the SILBOT engine's,
`Silbot.model _ Silbot.eventDrivenReading` (`Assemble/Matter/Silbot.lean`: event-driven
activation "as soon as" a particle has a neighbour, `Silbot.EDAtOnce` since hub task 7790, one-hop
view, SILBOT physics); the facts below are
the same facts, proved over it with the SILBOT stay program `Silbot.stayProgram`.

| Fact | Lean declaration | Status |
|---|---|---|
| Two contracted particles at the non-adjacent nodes `(0,0)`, `(3,0)` form an admitted instance | `farInstance_admitted` | PROVED |
| On it the goal is met: the stay program has an admitted event-driven run (nobody is triggered, nobody is activated) that scatters | `far_quiet_admissible`, `far_goal` | PROVED |
| On it the stay program solves the task in every admitted run | `far_solves` | PROVED |
| Two contracted particles at the adjacent nodes `(0,0)`, `(1,0)` (`lineInstance 2`) form an admitted instance, its start is not scattered | `nearInstance_admitted`, `nearInstance_not_scattered` | PROVED |
| On it the stay program does not meet the goal (so the goal is not trivial) | `near_goal_fails` | PROVED |

Admitted SILBOT runs keep the particles on distinct nodes (`Silbot.Run.valid`), which settles D8 of
hub task 147 for this model.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.Sanity

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-- A contracted start whose particles occupy disjoint nodes is a valid SILBOT start. -/
theorem valid_of_contracted {n : ℕ} (init : Fin n → Amp) (hc : ∀ i, (init i).tail = none)
    (hx : Exclusive init) : Silbot.Valid init := by
  refine ⟨fun i => by simp [Amp.WellFormed, hc i], fun i j hij => ⟨fun h => ?_, ?_⟩⟩
  · have hj : (init i).head ∈ (init j).occupied := by rw [h]; exact Amp.mem_occupied_head _
    exact Finset.disjoint_left.mp (hx i j hij) (Amp.mem_occupied_head _) hj
  · intro x y hu
    rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [hc i] at h

/-- The run in which no particle is ever activated, with a common orientation. -/
def quietRun (n : ℕ) : Silbot.Run (Fin n) := ⟨fun _ => .idle, fun _ => ⟨0, false⟩⟩

/-- In the quiet run nothing changes and no decision is held. -/
theorem quiet_state {n : ℕ} (P : Silbot.Program) (sig : Silbot.Sensing) (init : Fin n → Amp)
    (t : ℕ) : (quietRun n).state P sig init t = ⟨init, fun _ => none⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show ((quietRun n).state P sig init t).step P sig _ .idle = _
    rw [ih]
    rfl

/-! ## Two contracted particles at non-adjacent nodes -/

/-- Two contracted particles, at the nodes `(0,0)` and `(3,0)`. -/
def farInstance : MatterInstance where
  n := 2
  init := fun i => ⟨![((0 : ℤ), (0 : ℤ)), (3, 0)] i, none⟩
  target := ∅
  object := ∅
  site₁ := (0, 0)
  site₂ := (0, 0)
  sources := ∅
  cost := 0
  colour := fun _ => false
  h := 0
  α := 1
  δ := 0

/-- The occupied nodes of `farInstance` are the two non-adjacent nodes of `farNodes`, namely `(0, 0)` and `(3, 0)`; `far_support` uses this to identify the support of a stay run with the start configuration. -/
theorem farInstance_occupied : farInstance.occupied = farNodes := by
  ext x
  simp [MatterInstance.occupied, occupiedNodes, farInstance, Amp.occupied, Fin.exists_fin_two,
    farNodes]

/-- `farInstance` is physically valid: both particles are well formed (`Amp.WellFormed`, each contracted with tail `none`) and the occupied nodes of distinct particles are disjoint (`Exclusive`). `farInstance_admitted` uses the exclusion component. -/
theorem farInstance_physicallyValid : farInstance.PhysicallyValid := by
  refine ⟨fun _ => trivial, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [farInstance, Amp.occupied]

/-- **The instance is admitted** by `model_event_driven`: two particles, contracted, on distinct
nodes; it is disconnected, which the shape `any` allows. -/
theorem farInstance_admitted (P : Silbot.Program) : model_event_driven.admits P farInstance :=
  ⟨by decide, trivial, valid_of_contracted _ (fun _ => rfl) farInstance_physicallyValid.2,
    fun _ => rfl⟩

/-- The two particles of the instance are not neighbours. -/
theorem far_not_adj (i j : Fin farInstance.n) (hij : i ≠ j) :
    ¬ lattice.Adj (farInstance.init i).head (farInstance.init j).head := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact not_adj_origin_three
  · exact not_adj_three_origin
  · exact absurd rfl hij

/-- **The quiet run is an admitted event-driven run** of every program on the instance: no
particle has a neighbour, so no trigger event occurs and nobody need be activated. -/
theorem far_quiet_admissible (P : Silbot.Program) :
    Silbot.Admissible Silbot.eventDrivenReading P farInstance (quietRun farInstance.n) := by
  refine ⟨trivial, fun t i => ⟨fun h => (by cases h), fun h => (by cases h)⟩,
    fun t i h => (by cases h), fun t j h => (by cases h), ?_, ?_, ?_⟩
  · rintro t i - ⟨-, j, hij, hadj⟩
    rw [quiet_state] at hadj
    exact absurd hadj (far_not_adj i j hij)
  · intro t i _ hexp
    rw [quiet_state] at hexp
    obtain ⟨w, hw⟩ := hexp
    cases hw
  · intro t i hp
    rw [quiet_state] at hp
    exact absurd rfl hp

/-- Under the stay program the occupied nodes of every run from the instance are its start. -/
theorem far_support (r : Silbot.Run (Fin farInstance.n)) (sig : Silbot.Sensing) (t : ℕ) :
    Silbot.support (r.state Silbot.stayProgram sig farInstance.init t).shape = farNodes := by
  rw [(Silbot.stay_shape farInstance.init (fun _ => rfl) r sig t).1]
  exact (Silbot.support_eq_occupiedNodes _).trans farInstance_occupied

/-- **The goal is met** on the instance: the stay program has an admitted run in which the
particles are scattered and stay where they are. -/
theorem far_goal : model_event_driven.goal Silbot.stayProgram farInstance := by
  refine ⟨quietRun farInstance.n, far_quiet_admissible _, ?_, 0, ⟨?_, ?_⟩, trivial⟩
  · show Specs.ScattersParticles (fun t => Silbot.support
      ((quietRun farInstance.n).state Silbot.stayProgram _ farInstance.init t).shape)
    exact scatters_iff.2 ⟨0, by rw [far_support]; exact farNodes_scattered,
      fun t _ => by rw [far_support, far_support]⟩
  · beta_reduce; rw [far_support]; exact farNodes_scattered
  · intro t _; beta_reduce; rw [far_support, far_support]

/-- **The stay program solves the task** on the instance: an admitted run exists, and every
admitted run scatters. -/
theorem far_solves : model_event_driven.Solves Silbot.stayProgram farInstance := by
  refine ⟨⟨quietRun farInstance.n, far_quiet_admissible _⟩, fun r _ => ⟨0, ⟨?_, ?_⟩, trivial⟩⟩
  · beta_reduce; rw [far_support]; exact farNodes_scattered
  · intro t _; beta_reduce; rw [far_support, far_support]

/-! ## Two contracted particles at adjacent nodes -/

/-- **The adjacent start is admitted**: two contracted particles at `(0,0)` and `(1,0)`. -/
theorem nearInstance_admitted (P : Silbot.Program) : model_event_driven.admits P (lineInstance 2) :=
  ⟨by decide, trivial, valid_of_contracted _ (fun _ => rfl) (lineInstance_exclusive 2),
    fun _ => rfl⟩

/-- The particles of `lineInstance 2` are contracted. -/
theorem nearInstance_contracted : ContractedInit (lineInstance 2).init := fun _ => rfl

/-- The adjacent start is not scattered. -/
theorem nearInstance_not_scattered : ¬ Scattered (lineInstance 2).occupied := by
  intro h
  refine h (0, 0) ?_ (1, 0) ?_ adj_origin_one
  · rw [MatterInstance.occupied, occupiedNodes]
    exact ⟨(0 : Fin 2), by simp [lineInstance, Amp.occupied]⟩
  · rw [MatterInstance.occupied, occupiedNodes]
    exact ⟨(1 : Fin 2), by simp [lineInstance, Amp.occupied]⟩

/-- **The goal is not trivial**: on the admitted adjacent start the stay program has no run
that meets the goal. -/
theorem near_goal_fails : ¬ model_event_driven.goal Silbot.stayProgram (lineInstance 2) := by
  rintro ⟨r, -, -, T, ⟨hsc, -⟩, -⟩
  have hS : Silbot.support (r.state Silbot.stayProgram Silbot.eventDrivenReading.sensing
      (lineInstance 2).init T).shape = (lineInstance 2).occupied := by
    rw [(Silbot.stay_shape (lineInstance 2).init (fun _ => rfl) r _ T).1]
    exact Silbot.support_eq_occupiedNodes _
  apply nearInstance_not_scattered
  intro x hx y hy
  rw [← hS] at hx hy
  exact hsc x hx y hy

end MobilityMatters.Survey.ScatteringAmoebots.Sanity
