module

public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Dynamic
public import MobilityMatters.Assemble.GraphAgents.UniformForm
public import MobilityMatters.Survey.Dispersion.Models.Async
public import MobilityMatters.Survey.Dispersion.Models.Base
public import MobilityMatters.Survey.Dispersion.Models.Byzantine
public import MobilityMatters.Survey.Dispersion.Models.Common
public import MobilityMatters.Survey.Dispersion.Models.Crash
public import MobilityMatters.Survey.Dispersion.Models.CrashGrid
public import MobilityMatters.Survey.Dispersion.Models.CrashGridOriented
public import MobilityMatters.Survey.Dispersion.Models.Global
public import MobilityMatters.Survey.Dispersion.Models.Grid
public import MobilityMatters.Survey.Dispersion.Models.GridOriented
public import MobilityMatters.Survey.Dispersion.Models.Ring
public import MobilityMatters.Survey.Dispersion.Models.Rooted
public import MobilityMatters.Survey.Dispersion.Models.StrongByzantine

@[expose] public section

/-!
# Dispersion time lower bounds in the generated models with the team in the instance

Migration status (task 90, 16 Nov 2026): MIGRATED. Every statement reads the composed engine at
the parts of the axes, `Compose.partsOf axes goal` (`compose`, `composeU`, `composeT`,
`composeTCounted`; the dynamic builder `Assemble/GraphAgents/Dynamic.lean`, `composeTCountedDyn`,
with the round graphs read by `Compose.dynamicsReading`).  The legacy statements are
recovered in `Assemble/GraphAgents/RestateCheck.lean` (section `ut`: `*_old`, `*_legacy`).

Since 6 Nov 2026 (lane L4b of `proof/team-from-instance-plan.md`) the generated models of the
family `dispersion` are `Assemble.GraphAgentsTeam.assembleT axes familyGoal`: an algorithm is one
index-free program (`UniformGraphAlgorithm`), run by the team of the instance, and the time
obligations are `NeedsOmegaTimeT` (one constant, chosen after the program, and the **growth
clause**: the bound itself, here a function of the team, is at least `N` on the witness).

The lower-bound files (`RingTimeLower`, `AsyncTimeLower`, `GridTimeLower`, `GridFaultTimeLower`,
`RingTimeLowerGlobal`, `GridOrientedTimeLower`) prove their bound for the fixed-team assembler
`compose axes familyGoal false (partsOf axes familyGoal)` with **one constant for every algorithm** (`c = 2`, chosen before the
algorithm, `UniformTimeLower`).  This file lifts such a bound to the generated model:
`needsOmegaTimeT_team`.  The lift runs the program with a team `k` large enough for the bound
to be at least `N` (`uniformRun u () k` is a fixed-team algorithm of team `k`), applies the
uniform bound to it, and reads the witness back (its team is `k`).

The framework's `teamFromInstance_needsOmegaT_of_uniform` is the same argument, but its
hypothesis `hrun : ∀ u x k, M.agents (run u x k) = k` fails here at `k = 0`
(`uniformRun u () 0` has the team `max 1 0 = 1`); the instances of the engine have a team of at
least one (`GraphAgentInstance.hteam`), so only positive teams are used, and the lemma below
asks for a positive `k` in its growth hypothesis.

**What the lift does not give: non-vacuity.**  `NeedsOmegaTimeT` speaks of the programs that
meet the goal on *every* admitted instance, of *every* team.  The library has no such program for
dispersion (`Assemble.GraphAgents.assemble_dispersion_one_agent_solver` is a fixed team of one,
`model_dispersion_base_two_agents_solve` one instance of two agents); a uniform dispersion
program (a DFS of Kshemkalyani–Ali kind) is not formalised.  So the discharges below are proved
but their non-vacuity is pending (`verify/survey/dispersion.md`, "The team from the instance").

Later on 6 Nov 2026 such a program was formalised: `UniformRotor.rotorProgram`, a handshake
rotor-router, meets the goal on every admitted instance of the variants with unique labels,
`k ≤ n`, a connected topology, readable co-located agents, no faults and any fair schedule
(`UniformRotorSolver.rotor_meets`); `UniformRotorRows.lean` pairs ten of the discharges below with
it.  The crash and Byzantine variants are not covered.
-/

namespace MobilityMatters.Survey.Dispersion.UniformTime

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models

/-- **A time lower bound with one constant for every algorithm** of the fixed-team assembler
(the constant is chosen before the algorithm), in the time convention of `NeedsOmegaTime` (an
algorithm without a uniform time bound meets the bound). -/
def UniformTimeLower (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (f : GraphAgentInstance → ℕ) (epochs : Bool := false) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ a : (compose axes goal epochs (partsOf axes goal)).Algo,
    (∀ w, (compose axes goal epochs (partsOf axes goal)).admits a w → (compose axes goal epochs (partsOf axes goal)).Solves a w) →
    ∃ w, (compose axes goal epochs (partsOf axes goal)).admits a w ∧
      (¬ (compose axes goal epochs (partsOf axes goal)).timeBounded a w ∨ f w ≤ c * (compose axes goal epochs (partsOf axes goal)).time a w + c)

/-- The form of `RingTimeLower.time_lower_uniform` and `GridTimeLower.time_lower_uniform` (with
a size clause, and without the `timeBounded` disjunct) gives `UniformTimeLower`. -/
theorem UniformTimeLower.of_sized {epochs : Bool} {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {f : GraphAgentInstance → ℕ}
    (h : ∃ c : ℕ, 0 < c ∧ ∀ a : (compose axes goal epochs (partsOf axes goal)).Algo,
      (∀ w, (compose axes goal epochs (partsOf axes goal)).admits a w → (compose axes goal epochs (partsOf axes goal)).Solves a w) →
      ∀ N : ℕ, ∃ w, (compose axes goal epochs (partsOf axes goal)).admits a w ∧ (compose axes goal epochs (partsOf axes goal)).size w ≥ N ∧
        f w ≤ c * (compose axes goal epochs (partsOf axes goal)).time a w + c) :
    UniformTimeLower axes goal f epochs := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun a hs => ?_⟩
  obtain ⟨w, hw, -, hle⟩ := h a hs 0
  exact ⟨w, hw, Or.inr hle⟩

/-- The form of `AsyncTimeLower.time_lower_any_uniform` and
`GridFaultTimeLower.grid_time_lower_any_uniform` (a fixed constant `c`, a size clause, the
`timeBounded` disjunct) gives `UniformTimeLower`. -/
theorem UniformTimeLower.of_sized_any {epochs : Bool} {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {f : GraphAgentInstance → ℕ} (c : ℕ) (hc : 0 < c)
    (h : ∀ a : (compose axes goal epochs (partsOf axes goal)).Algo,
      (∀ w, (compose axes goal epochs (partsOf axes goal)).admits a w → (compose axes goal epochs (partsOf axes goal)).Solves a w) →
      ∀ N : ℕ, ∃ w, (compose axes goal epochs (partsOf axes goal)).admits a w ∧ (compose axes goal epochs (partsOf axes goal)).size w ≥ N ∧
        (¬ (compose axes goal epochs (partsOf axes goal)).timeBounded a w ∨
          f w ≤ c * (compose axes goal epochs (partsOf axes goal)).time a w + c)) :
    UniformTimeLower axes goal f epochs := by
  refine ⟨c, hc, fun a hs => ?_⟩
  obtain ⟨w, hw, -, hle⟩ := h a hs 0
  exact ⟨w, hw, hle⟩

/-- **The lift**: a uniform-constant time lower bound of the fixed-team assembler, in a bound
that grows with the team, is the `NeedsOmegaTimeT` of the uniform model. -/
theorem needsOmegaTimeT_of_uniform {epochs : Bool} (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (f : GraphAgentInstance → ℕ)
    (hgrow : ∀ N, ∃ k, 1 ≤ k ∧ ∀ w : GraphAgentInstance, w.team = k → N ≤ f w)
    (h : UniformTimeLower axes goal f epochs) :
    NeedsOmegaTimeT (composeU axes goal epochs (partsOf axes goal)) f := by
  intro u hsol
  obtain ⟨c, hc, hall⟩ := h
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨k, hk1, hk⟩ := hgrow N
  let a := (partsOf axes goal).uniformRun (axes := axes) (goal := goal) (epochs := epochs) u () k
  have ha : (compose axes goal epochs (partsOf axes goal)).agents a = k := Nat.max_eq_right hk1
  have hs : ∀ w, (compose axes goal epochs (partsOf axes goal)).admits a w → (compose axes goal epochs (partsOf axes goal)).Solves a w := by
    intro w hw
    have hteam : w.team = k := hw.1.trans ha
    have hw' : (composeU axes goal epochs (partsOf axes goal)).admits u w := (composeU_admits _ _ _ _ _ _).2 hw.2
    have hsw := hsol w hw' trivial
    change (compose axes goal epochs (partsOf axes goal)).Solves ((partsOf axes goal).uniformRun (axes := axes) (goal := goal) (epochs := epochs) u () w.team) w at hsw
    rw [hteam] at hsw
    exact hsw
  obtain ⟨w, hw, hle⟩ := hall a hs
  have hteam : w.team = k := hw.1.trans ha
  refine ⟨w, (composeU_admits _ _ _ _ _ _).2 hw.2, trivial, hk w hteam, ?_⟩
  change ¬ (compose axes goal epochs (partsOf axes goal)).timeBounded
    ((partsOf axes goal).uniformRun (axes := axes) (goal := goal) (epochs := epochs) u () w.team) w ∨
    f w ≤ c * (compose axes goal epochs (partsOf axes goal)).time
    ((partsOf axes goal).uniformRun (axes := axes) (goal := goal) (epochs := epochs) u () w.team) w + c
  rw [hteam]
  exact hle

/-- **The lift, for a bound in the team**: for a generated model `M` (equal to the uniform
model) and a bound `g (team)` with `g` unbounded, the generated obligation
`NeedsOmegaTimeT M (fun w => g (M.team w))` follows from the uniform-constant bound. -/
theorem needsOmegaTimeT_team {epochs : Bool} {M : Model} {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    (hM : M = composeU axes goal epochs (partsOf axes goal)) (g : ℕ → ℕ) (hgrow : ∀ N, ∃ k, 1 ≤ k ∧ N ≤ g k)
    (h : UniformTimeLower axes goal (fun w => g w.team) epochs) :
    NeedsOmegaTimeT M (fun w => g (M.team w)) := by
  subst hM
  refine needsOmegaTimeT_of_uniform axes goal (fun w => g w.team) ?_ h
  intro N
  obtain ⟨k, hk1, hk⟩ := hgrow N
  exact ⟨k, hk1, fun w hw => hw ▸ hk⟩

/-- **The time bounds do not read the memory**: the model with counted identifiers
(`assembleTCounted`, 12 Nov 2026) differs from the uniform model only in `bits`, so a time lower
bound of the one is a time lower bound of the other. -/
theorem needsOmegaTimeT_counted {epochs : Bool} {axes : GraphAgentAxes} {goal : GraphAgentGoal}
    {f : GraphAgentInstance → ℕ} (h : NeedsOmegaTimeT (composeU axes goal epochs (partsOf axes goal)) f) :
    NeedsOmegaTimeT (composeTCounted axes goal epochs (partsOf axes goal)) f := h

/-- **The lift, for a model with counted identifiers** (12 Nov 2026): as `needsOmegaTimeT_team`. -/
theorem needsOmegaTimeT_team_counted {epochs : Bool} {M : Model} {axes : GraphAgentAxes}
    {goal : GraphAgentGoal}
    (hM : M = composeTCounted axes goal epochs (partsOf axes goal)) (g : ℕ → ℕ) (hgrow : ∀ N, ∃ k, 1 ≤ k ∧ N ≤ g k)
    (h : UniformTimeLower axes goal (fun w => g w.team) epochs) :
    NeedsOmegaTimeT M (fun w => g (M.team w)) := by
  subst hM
  exact needsOmegaTimeT_counted
    (needsOmegaTimeT_team (M := composeU axes goal epochs (partsOf axes goal)) rfl g hgrow h)

/-- The team grows without bound. -/
theorem grow_id : ∀ N, ∃ k, 1 ≤ k ∧ N ≤ (fun k : ℕ => k) k :=
  fun N => ⟨max 1 N, Nat.le_max_left 1 N, Nat.le_max_right 1 N⟩

/-- The square root of the team grows without bound. -/
theorem grow_sqrt : ∀ N, ∃ k, 1 ≤ k ∧ N ≤ Nat.sqrt k := by
  intro N
  refine ⟨max 1 (N * N), Nat.le_max_left 1 (N * N), ?_⟩
  calc N = Nat.sqrt (N * N) := (Nat.sqrt_eq N).symm
    _ ≤ Nat.sqrt (max 1 (N * N)) := Nat.sqrt_le_sqrt (Nat.le_max_right 1 (N * N))

/-- **The lift, for a model on dynamic graphs with counted identifiers** (11 Nov 2026): the
uniform-constant bound of the static fixed-team assembler lifts to the static counted model, and
from there to the dynamic one (`needsOmegaTimeT_dyn_counted`: a static run is a dynamic run). -/
theorem needsOmegaTimeT_team_counted_dyn {M : Model} {axes : GraphAgentAxes}
    {goal : GraphAgentGoal} (hgoal : goal.family = .dispersion) (hf : axes.faults = .none)
    (hcomm : (communicationOf axes.communication).glob = false)
    (htop : (topologyOf axes.topology).connected)
    (hM : M = composeTCountedDyn axes goal (dynamicsReading axes.dynamics)
      (partsOf axes goal))
    (g : ℕ → ℕ) (hgrow : ∀ N, ∃ k, 1 ≤ k ∧ N ≤ g k)
    (h : UniformTimeLower axes goal (fun w => g w.team)) :
    NeedsOmegaTimeT M (fun w => g (M.team w)) := by
  subst hM
  exact needsOmegaTimeT_dynP_counted _ hgoal hf hcomm (dynamicsReading_full axes.dynamics)
    (fun w hw => hw.2.2.2.2.2.2.1 htop)
    (needsOmegaTimeT_team_counted (M := composeTCounted axes goal false (partsOf axes goal)) rfl g
      hgrow h)

/-! ## The generated models of the variants with a booked time row

Since 12 Nov 2026 they are the models with counted identifiers (`assembleTCounted`); the time
rows are lifted by `needsOmegaTimeT_team_counted`. -/

/-- The generated model `model_base` of the base variant (static undirected arbitrary graph, `k ≤ n` robots with unique labels, arbitrary initial placement, synchronous scheduler, local communication, no faults) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_base` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_base familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_base_eq : model_base = composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal) :=
  rfl
/-- The generated model `model_rooted` of the rooted variant (as the base variant, with all robots starting on one node, `initial := .rooted`) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_rooted` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_rooted familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_rooted_eq : model_rooted = composeTCounted axes_rooted familyGoal false (partsOf axes_rooted familyGoal) :=
  rfl
/-- The generated model `model_async` of the asynchronous variant (as the base variant, with the asynchronous scheduler, `timing := .async`) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_async` and the family goal `familyGoal`, with `epochs = true` (time counted in epochs of the asynchronous scheduler), with the parts `partsOf axes_async familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_async_eq : model_async = composeTCounted axes_async familyGoal true (partsOf axes_async familyGoal) :=
  rfl
/-- The generated model `model_global` of the variant with global communication (as the base variant, with `communication := .global`) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_global` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_global familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_global_eq : model_global = composeTCounted axes_global familyGoal false (partsOf axes_global familyGoal) :=
  rfl
/-- The generated model `model_ring` of the ring variant (as the base variant, on a ring) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_ring` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_ring familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_ring_eq : model_ring = composeTCounted axes_ring familyGoal false (partsOf axes_ring familyGoal) :=
  rfl
/-- The generated model `model_grid` of the grid variant (as the base variant, on an unoriented grid) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_grid` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_grid familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_grid_eq : model_grid = composeTCounted axes_grid familyGoal false (partsOf axes_grid familyGoal) :=
  rfl
/-- The generated model `model_grid_oriented` of the oriented-grid variant (as the base variant, on an oriented grid) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_grid_oriented` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_grid_oriented familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_grid_oriented_eq :
    model_grid_oriented = composeTCounted axes_grid_oriented familyGoal false (partsOf axes_grid_oriented familyGoal) :=
  rfl
-- `model_directed`, `model_directed_hop` are the directed engine since 12 Nov 2026 (defect queue
-- item 37, `Assemble/DirectedAgents.lean`); their rows are in `DirectedModelRows.lean`.
-- `model_dynamic_global` is the capability model `assembleCap` since 11 Nov 2026 (its time row is
-- `DynGlobalRows.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_nonvacuous`).
/-- The generated model `model_crash` of the crash-fault variant (as the base variant, with one crash fault, `crashes := 1`) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_crash` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_crash familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_crash_eq : model_crash = composeTCounted axes_crash familyGoal false (partsOf axes_crash familyGoal) :=
  rfl
/-- The generated model `model_crash_grid` of the crash-fault grid variant (an unoriented grid, one crash fault) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_crash_grid` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_crash_grid familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_crash_grid_eq : model_crash_grid = composeTCounted axes_crash_grid familyGoal false (partsOf axes_crash_grid familyGoal) :=
  rfl
/-- The generated model `model_crash_grid_oriented` of the crash-fault oriented-grid variant (an oriented grid, one crash fault) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_crash_grid_oriented` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_crash_grid_oriented familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_crash_grid_oriented_eq :
    model_crash_grid_oriented = composeTCounted axes_crash_grid_oriented familyGoal false (partsOf axes_crash_grid_oriented familyGoal) :=
  rfl
/-- The generated model `model_byzantine` of the weak Byzantine variant (as the base variant, with `faults := .weakByzantine`, one faulty robot and labels in `[1, k^2]`) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_byzantine` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_byzantine familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_byzantine_eq : model_byzantine = composeTCounted axes_byzantine familyGoal false (partsOf axes_byzantine familyGoal) :=
  rfl
/-- The generated model `model_strong_byzantine` of the strong Byzantine variant (as the base variant, with `faults := .strongByzantine`, one faulty robot and labels in `[1, k^2]`) is, by definition (`rfl`), the model with counted identifiers `composeTCounted` at its axes `axes_strong_byzantine` and the family goal `familyGoal`, with `epochs = false`, with the parts `partsOf axes_strong_byzantine familyGoal`; so its time rows can be lifted by `needsOmegaTimeT_team_counted`. -/
theorem model_strong_byzantine_eq :
    model_strong_byzantine = composeTCounted axes_strong_byzantine familyGoal false (partsOf axes_strong_byzantine familyGoal) :=
  rfl

#print axioms needsOmegaTimeT_of_uniform
#print axioms needsOmegaTimeT_team

end MobilityMatters.Survey.Dispersion.UniformTime
