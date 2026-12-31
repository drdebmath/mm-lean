module

public import MobilityMatters.Survey.Gathering.HeribanTwoLightsConvergence
public import MobilityMatters.Survey.Gathering.HeribanTwoLightsAsyncNonRigid
public import MobilityMatters.Assemble.Plane.ArbitraryLights.Compose

@[expose] public section

/-!
Migration: concrete model and assumption readings below use the composed parts.
Their public statements are definitionally equal to the former concrete legacy readings.
Existing proof statuses are unchanged.

# Two-colour rendezvous in the generated plane model

Algorithm 1 of Heriban2018Optimally solves every admitted two-robot start.

**Since 11 Nov 2026 the ASYNC runs of the plane assembler are event runs** (separate Look,
Compute and Move events, stale snapshots, robots seen while moving; `Assemble/PlaneEventModel.lean`).
The solver is proved there by `HeribanTwoLightsAsync.gathersN` (`HeribanTwoLightsAsyncNonRigid`:
every fair event run gathers, from any start and any colours, with non-rigid moves): the rows are
real ASYNC results, no longer "SSYNC SEMANTICS".  The round convergence theorem
(`native_gathers`) is kept: it is the SSYNC fact, and the atomic-round reading of ASYNC.
-/

namespace MobilityMatters.Survey.Gathering.HeribanTwoLights

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.TwoRobotNormalised

/-- Every fair round execution of the actual native program gathers. -/
theorem native_gathers
    (e : Execution (planeAlgorithm.system axes_two_lights)
      (planeAlgorithm.algorithm axes_two_lights)) (hfair : e.sched.Fair) :
    ∃ T g, ∀ t ≥ T, ∀ i, (e.conf t i).1.1 = g := by
  apply rendezvous_gathers hfair one_pos (fun t i => (e.conf t i).1)
    (fun t => (e.adv t).travel)
  intro t
  rw [e.step_eq t]
  exact native_step _ _ _

noncomputable def algorithm : (Compose.compose axes_two_lights goal_two_lights parts_two_lights).Algo :=
  ⟨2, PlaneProgram.ofAlgo planeAlgorithm, (Compose.Parts.admissible_ofAlgo _ _
      planeAlgorithm_admissible.1 planeAlgorithm_admissible.2.1 planeAlgorithm_admissible.2.2)⟩

/-- A crash set within the budget `0` is empty. -/
theorem crashed_empty {F : Set (Fin 2)} (h : AtMostFaulty 0 F) : F = ∅ := by
  have h0 : F.ncard = 0 := Nat.le_zero.1 h.2
  exact (Set.ncard_eq_zero h.1).1 h0

/-- **Algorithm 1 gathers in every admitted event run** of the generated system (the event form
of the model's ASYNC runs, 11 Nov 2026), from any start and any colours. -/
theorem event_gathers {F : Multiset P} (r : PlaneEventRun axes_two_lights ((PlaneProgram.ofAlgo
    planeAlgorithm).at F)) (d : PlaneEventCrash r)
    (hb : AtMostFaulty (parts_two_lights.faults.budget axes_two_lights 2) d.crashed)
    (hc : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i) :
    parts_two_lights.goal.holdsEv parts_two_lights.faults r.posAt d.crashed d.crashAt F := by
  have hcr : d.crashed = ∅ := crashed_empty hb
  have hF : r.Fair := fun i T => hc i (by rw [hcr]; exact Set.notMem_empty i) T
  obtain ⟨p, T, hp⟩ := HeribanTwoLightsAsync.gathersN r hF
  show gatheringHolds r.posAt
  exact ⟨T, p, fun t ht i => hp t ht i⟩

/-- The one algorithm solves every world with its team of two, for all admissible frames and
**fair event runs** (true ASYNC). -/
theorem algorithm_solves (w : (Compose.compose axes_two_lights goal_two_lights parts_two_lights).World) (hw : w.1.1 = 2) :
    (Compose.compose axes_two_lights goal_two_lights parts_two_lights).Solves algorithm w := by
  refine ⟨hw.symm, ?_⟩
  rw [if_pos ⟨rfl, rfl⟩]
  intro h r d hadmE
  obtain ⟨-, -, hb, hc, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmE
  exact event_gathers r d hb fun i hi T =>
    hc i hi (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T

/-- Row 33, fixed-team form: Heriban's two-colour solver (event-level ASYNC). -/
theorem obligation_Heriban2018Optimally_two_lights_2_fixed :
    Claim (Compose.compose axes_two_lights goal_two_lights parts_two_lights) (Bound.finite) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) := by
  refine ⟨algorithm, trivial, ?_, trivial, trivial,
    ⟨⟨⟨2, Compose.spreadInstance 2⟩, rfl, trivial, trivial⟩, rfl⟩, ?_⟩
  · intro _
    exact le_of_eq rfl
  · intro w hw
    exact algorithm_solves w hw.symm

/-- Non-vacuity: the two-colour program solves every admitted world, and a
one-colour program is admitted on a start of two distinct robots. -/
theorem nonvacuous :
    (∃ alg : (Compose.compose axes_two_lights goal_two_lights parts_two_lights).Algo, (Compose.compose axes_two_lights goal_two_lights parts_two_lights).colours alg = 2 ∧
      ∀ w, (Compose.compose axes_two_lights goal_two_lights parts_two_lights).admits alg w → (Compose.compose axes_two_lights goal_two_lights parts_two_lights).Solves alg w) ∧
    (∃ (alg : (Compose.compose axes_two_lights goal_two_lights parts_two_lights).Algo) (w : (Compose.compose axes_two_lights goal_two_lights parts_two_lights).World),
      (Compose.compose axes_two_lights goal_two_lights parts_two_lights).admits alg w ∧ (Compose.compose axes_two_lights goal_two_lights parts_two_lights).colours alg = 1 ∧
        Function.Injective w.1.2.start) :=
  ⟨⟨algorithm, rfl, fun w hw => algorithm_solves w hw.symm⟩,
    small_admitted goal_two_lights rfl rfl (by decide)⟩

/-- Row 34, fixed-team form: one colour cannot solve every admitted start. -/
theorem obligation_lb_Viglietta2013Rendezvous_two_lights_0_fixed :
    QuestionOn (Compose.compose axes_two_lights goal_two_lights parts_two_lights) (fun _ => True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite :=
  obligation_lb_Viglietta2013Rendezvous_two_lights_0_vacuous_fixed

/-- Row 35, fixed-team form: exactly two colours (event-level ASYNC). -/
theorem obligation_optimal_colours_two_lights_fixed :
    ColourComplexityIs (Compose.compose axes_two_lights goal_two_lights parts_two_lights) 2 := by
  refine ⟨⟨algorithm, le_of_eq rfl,
    ⟨⟨⟨2, Compose.spreadInstance 2⟩, rfl, trivial, trivial⟩, rfl⟩,
    fun w hw => algorithm_solves w hw.symm⟩, ?_⟩
  intro alg hall
  by_contra hlt
  push Not at hlt
  apply obligation_lb_Viglietta2013Rendezvous_two_lights_0_fixed
  obtain ⟨k, a, hadm⟩ := alg
  obtain rfl := team_two (goal := goal_two_lights) rfl hadm
  have hwf := wf_inst2 (mem := .lights) (mv := .nonRigid 1) (sch := .async) goal_two_lights rfl rfl
  exact ⟨⟨2, a, hadm⟩, trivial, fun _ => Nat.lt_succ_iff.1 hlt, trivial, trivial,
    ⟨⟨⟨2, inst2⟩, hwf⟩, rfl, trivial⟩, fun w hw _ => hall w hw⟩

/-! ## The uniform model with the colours the program chooses

`model_two_lights_program_lights` is `composeT`: one program for the team of the instance,
which is always two (`TeamClass.assembleT_teamAt_two`), every robot starting with the colour
the program chooses. -/

/-- Row 33, with program-chosen colours (event-level ASYNC). -/
theorem obligation_Heriban2018Optimally_two_lights_2_program_lights :
    Claims.gathering.obligation_Heriban2018Optimally_two_lights_2
      model_two_lights_program_lights model_two_lights_program_lights_assumptions :=
  TeamClass.claimT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (Compose.composeT_claim_exact_of_solver _ _ algorithm 2 (le_of_eq rfl)
      ⟨⟨⟨2, Compose.spreadInstance 2⟩, rfl, trivial, trivial⟩, rfl⟩
      (fun w hw => algorithm_solves w hw.symm))

/-! ## The generated rows, over the model with arbitrary initial colours (6 Nov 2026)

The sources of `two-lights` are self-stabilizing ([Heriban2018Optimally] Theorem 1,
[Viglietta2013Rendezvous] Theorem 2.7, [Das2016Lights] Theorem 3.3): the initial colours are
arbitrary, and `model_two_lights` is the arbitrary-light composed model (fix queue item 9).
Algorithm 1 gathers from every configuration (`rendezvous_gathers` reads no initial colour),
so it solves every instance of the model (`PlaneArbitraryLights.Compose.solves_of_event_runs`); the
one-colour impossibility of the old model holds here, since its instances are instances of
this one with the program's colours (`PlaneArbitraryLights.Compose.questionOnT_of_old`). -/

/-- The uniformization of Algorithm 1. -/
noncomputable def algorithmU : model_two_lights.Algo :=
  ⟨PlaneUniformProgram.ofProgram algorithm.2.1,
    Compose.Parts.uniform_admissible parts_two_lights axes_two_lights goal_two_lights rfl _⟩

/-- **Algorithm 1 solves every instance**, from every start and every pair of colours. -/
theorem algorithmU_solves (w : model_two_lights.World) : model_two_lights.Solves algorithmU w :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.solves_of_event_runs axes_two_lights
    goal_two_lights parts_two_lights algorithm.2.1 _ ⟨rfl, rfl⟩ (fun _ r d _ hb hc => event_gathers
        r d hb hc) w w.2.1

/-- A world of the model: a two-robot start of the old one, with the program's colours. -/
noncomputable def w₀ : model_two_lights.World :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.liftWorld parts_two_lights rfl algorithmU.1
    ⟨⟨2, inst2⟩,
    wf_inst2 (mem := .lights) (mv := .nonRigid 1) (sch := .async) goal_two_lights rfl rfl⟩

/-- **Row 33**: Algorithm 1 meets the goal on every instance, from arbitrary initial colours,
with two colours, under true (event-level) ASYNC. -/
theorem obligation_Heriban2018Optimally_two_lights_2_discharged :
    Claims.gathering.obligation_Heriban2018Optimally_two_lights_2 model_two_lights
      model_two_lights_assumptions :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.claimT_of_solves _ _ _ algorithmU 2 w₀
    (fun _ => le_of_eq rfl) algorithmU_solves

/-- **Row 34**: no uniform one-colour program solves every instance; the old model's
impossibility, transferred (its round counter-execution is an event run,
`Compose.compose_solves_gathers_round`).  The non-vacuity witness is row 33, event-level. -/
theorem obligation_lb_Viglietta2013Rendezvous_two_lights_0_discharged :
    Claims.gathering.obligation_lb_Viglietta2013Rendezvous_two_lights_0 model_two_lights
      model_two_lights_assumptions :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.questionOnT_of_old _ _ _ rfl 1
    obligation_lb_Viglietta2013Rendezvous_two_lights_0_vacuous

/-- **Row 35**: exactly two colours, uniformly, from arbitrary colours (event-level ASYNC). -/
theorem obligation_optimal_colours_two_lights_discharged :
    Claims.gathering.obligation_optimal_colours_two_lights model_two_lights
      model_two_lights_assumptions :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 1)
    obligation_Heriban2018Optimally_two_lights_2_discharged
    obligation_lb_Viglietta2013Rendezvous_two_lights_0_discharged

/-- **Non-vacuity in the generated model**: a uniform two-colour program meets the goal on
every instance (row 33), and a uniform one-colour program covers a start of two distinct
robots. -/
theorem nonvacuousT :
    ClaimT model_two_lights .finite (Bound.atMost (fun _ => 2)) .finite .finite ∧
    ∃ (u : model_two_lights.Algo) (w : model_two_lights.World),
      Covers model_two_lights .finite 0 u w ∧ model_two_lights.coloursAt u w = 1 ∧
        Function.Injective w.1.base.2.start := by
  refine ⟨obligation_Heriban2018Optimally_two_lights_2_discharged, ?_⟩
  obtain ⟨alg, w, hw, hc, hinj⟩ := nonvacuous.2
  obtain ⟨u, -, hcu⟩ := TeamClass.assembleT_coloursAt_of_old _ _ alg w hw
  obtain ⟨hcov, hcol⟩ := MobilityMatters.Assemble.PlaneArbitraryLights.Compose.covers_lift
    axes_two_lights goal_two_lights parts_two_lights rfl u w
  exact ⟨u, MobilityMatters.Assemble.PlaneArbitraryLights.Compose.liftWorld
      parts_two_lights rfl u.1 w,
    hcov, hcol.trans (hcu.trans hc), hinj⟩

end MobilityMatters.Survey.Gathering.HeribanTwoLights
