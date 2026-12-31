module

public import MobilityMatters.Survey.Gathering.TwoFcomNative
public import MobilityMatters.Assemble.Plane.ArbitraryLights.ComposeFacts
public import MobilityMatters.Variants.Gathering.TwoFcomConvergence
public import MobilityMatters.Survey.Gathering.TeamClass
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFcomSsync

@[expose] public section

/-!
# Rendezvous with three external-light colours in the survey's model

Source: Flocchini2016Constant, Algorithm 3 and Theorem 16 (PDF pp. 12--13):
two robots with an external light of three colours rendezvous under a fair
SSYNC scheduler with non-rigid moves, no unit or axis agreement, from any
start and any initial colouring.  This file states the result over the
survey's fixed-team assembler `Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
  parts_two_fcom_ssync`, and discharges the
survey's row `obligation_Flocchini2016Constant_two_fcom_ssync_0` (three colours suffice) over the
generated uniform model `model_two_fcom_ssync` (`assembleT`, 6 Nov 2026).

| Source item | Lean declaration | Status |
|---|---|---|
| Theorem 16 for native executions | `native_gathers` | PROVED |
| Algorithm 3 as an algorithm of the model | `algorithm` | DEFINED |
| Algorithm 3 solves every instance of the model | `algorithm_solves` | PROVED |
| the survey's claim: three colours suffice | `claim`, `obligation_Flocchini2016Constant_two_fcom_ssync_0_discharged` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.TwoFcomSolves

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.TwoFcomNative
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous

/-- Every fair SSYNC execution of the native program gathers the two robots. -/
theorem native_gathers
    (e : Execution (fcomAlgorithm.system axes_two_fcom_ssync)
      (fcomAlgorithm.algorithm axes_two_fcom_ssync)) (hss : SSExec e) :
    ∃ T g, ∀ t ≥ T, ∀ i, (e.conf t i).1.1 = g := by
  apply rendezvous_gathers hss.2 one_pos (fun t i => (e.conf t i).1) (fun t => (e.adv t).travel)
  intro t
  rw [e.step_eq t]
  exact native_step _ _ _

/-- Algorithm 3 as an algorithm of the model. -/
noncomputable def algorithm : (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
    parts_two_fcom_ssync).Algo := ⟨2, PlaneProgram.ofAlgo fcomAlgorithm,
    (Compose.Parts.admissible_ofAlgo _ _ fcomAlgorithm_admissible.1 fcomAlgorithm_admissible.2.1
    fcomAlgorithm_admissible.2.2)⟩

/-- **Theorem 16 of Flocchini2016Constant in the survey's model**: Algorithm 3 solves
Rendezvous in `(Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync)` on
    every instance of two robots, under arbitrary
frames, fair SSYNC activations and non-rigid moves with `δ = 1`. -/
theorem algorithm_solves (w : (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync
    parts_two_fcom_ssync).World) (hw : w.1.1 = 2) :
    (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync).Solves
        algorithm w := by
  refine ⟨hw.symm, ?_⟩
  intro h e _he0 hs _hf hfl
  have hnf : NoFaults e := (Compose.Parts.none_holdsRun parts_two_fcom_ssync e rfl).1 hfl
  have hg := native_gathers (e.toExecution hnf) hs
  exact hg

/-- **The survey's row**: three external-light colours suffice for rendezvous in SSYNC. -/
theorem claim :
    Claim (Compose.compose axes_two_fcom_ssync goal_two_fcom_ssync parts_two_fcom_ssync)
        Bound.finite (Bound.atMost fun _ => 3) Bound.finite Bound.finite := by
  refine ⟨algorithm, trivial, ?_, trivial, trivial, ⟨⟨⟨2, Compose.spreadInstance 2⟩, rfl, trivial,
      trivial⟩, rfl⟩, ?_⟩
  · intro _
    exact le_of_eq rfl
  · intro w hw
    exact algorithm_solves w hw.symm

/-- Row `obligation_Flocchini2016Constant_two_fcom_ssync_0` over the uniform model with the
colours the program chooses (`composeT`): the uniformization of Algorithm 3 meets the goal on every
    instance; every
instance has the team two, so the class of all admitted teams is the exact team two. -/
theorem obligation_Flocchini2016Constant_two_fcom_ssync_0_program_lights :
    Claims.gathering.obligation_Flocchini2016Constant_two_fcom_ssync_0
      model_two_fcom_ssync_program_lights model_two_fcom_ssync_program_lights_assumptions :=
  TeamClass.claimT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ rfl)
    (Compose.composeT_claim_exact_of_solver _ _ algorithm 3 (le_of_eq rfl)
      ⟨⟨⟨2, Compose.spreadInstance 2⟩, rfl, trivial, trivial⟩, rfl⟩
      (fun w hw => algorithm_solves w hw.symm))

/-! ## Over the generated model, with arbitrary initial colours (6 Nov 2026)

Theorem 16 of [Flocchini2016Constant] is self-stabilizing, so `model_two_fcom_ssync` is
the arbitrary-light composed model (fix queue item 9).  Algorithm 3 gathers from every
configuration (`native_gathers` reads no initial colour). -/

/-- The uniformization of Algorithm 3. -/
noncomputable def algorithmU : model_two_fcom_ssync.Algo :=
  ⟨PlaneUniformProgram.ofProgram algorithm.2.1,
    Compose.Parts.uniform_admissible parts_two_fcom_ssync axes_two_fcom_ssync goal_two_fcom_ssync
      rfl _⟩

/-- **Algorithm 3 solves every instance**, from every start and every pair of colours. -/
theorem algorithmU_solves (w : model_two_fcom_ssync.World) :
    model_two_fcom_ssync.Solves algorithmU w :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.solves_of_runs axes_two_fcom_ssync
    goal_two_fcom_ssync parts_two_fcom_ssync algorithm.2.1 _
    (fun _ e hs _ hfl => native_gathers (e.toExecution
      ((Compose.Parts.none_holdsRun parts_two_fcom_ssync e rfl).1 hfl)) hs) w w.2.1
    (by intro h; cases h.1)

/- The generated row over this model is discharged in `TwoRobotNormalised.lean`, where a
world of two robots is at hand (`obligation_Flocchini2016Constant_two_fcom_ssync_0_discharged`). -/

end MobilityMatters.Survey.Gathering.TwoFcomSolves

namespace MobilityMatters.Assemble.PlaneArbitraryLights.Compose

open MobilityMatters.Common MobilityMatters.Assemble.Plane MobilityMatters.Plane
  MobilityMatters.Formalization

/-! ## Arbitrary-light transfers from the model with the program's colours (16 Nov 2026, task 90)

**Location.**  These facts are about the composed arbitrary-light engine and belong in
`Assemble/Plane/ArbitraryLights/ComposeFacts.lean`, which is outside task 90's registered file
scope; they are kept here, in that file's namespace, so that they can be moved there verbatim.
They read no legacy definition.

The legacy `PlaneArbitraryLights.{planeUniformRun_eq, solves_old_of_new, old_coloursAt,
questionOnT_of_old, questionOnT_exact_of_old, covers_lift, claimT_exact_of_solves,
solves_of_event_runs}`, proved over the parts: the model with the program's colours is
`Plane.Compose.composeT axes goal X hacc`, and its instances lift to instances of
`composeT axes goal X` with the program's initial colour (`liftWorld`). -/

section Transfers

variable (axes : PlaneAxes) (goal : PlaneGoal) (X : Plane.Compose.Parts)
  (hacc : X.memory.access = axes.memory.access)

/-- The uniform run of an admitted program on a team the goal admits. -/
theorem uniformRun_eq (u : (composeT axes goal X).Algo) (k : ℕ) (hk : TeamOk goal.team k) :
    Plane.Compose.uniformRun axes goal (X.readings axes goal) (X.admitsIdle axes goal hacc) u () k =
      ⟨k, u.1.run k, u.2 k hk⟩ := by
  classical
  unfold Plane.Compose.uniformRun
  exact dite_eq_left_of_eq_true (eq_true hk)

/-- **Solving the lifted instance solves the instance of the model with the program's
colours.** -/
theorem solves_old_of_new (u : (composeT axes goal X).Algo)
    (w : (Plane.Compose.composeT axes goal X hacc).World)
    (h : (composeT axes goal X).Solves u (liftWorld X hacc u.1 w)) :
    (Plane.Compose.composeT axes goal X hacc).Solves u w := by
  change (Plane.Compose.compose axes goal X).Solves (Plane.Compose.uniformRun axes goal
    (X.readings axes goal) (X.admitsIdle axes goal hacc) u () w.1.1) w
  rw [uniformRun_eq axes goal X hacc u w.1.1 w.2.1]
  by_cases hev : (X.readings axes goal).events
  · have h' : ∀ (r : PlaneEventRun axes ((u.1.run w.1.1).at w.1.2.pattern))
        (d : PlaneEventCrash r), EventAdmitted axes X (u.1.run w.1.1) (liftWorld X hacc u.1 w).1
          rfl r d → X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt w.1.2.pattern := by
      have := h; simp only [composeT, hev, ↓reduceIte] at this; exact this
    refine ⟨rfl, ?_⟩
    simp only [hev, ↓reduceIte]
    intro hk r d hd
    refine h' r d (Compose.Parts.eventAdmitted_mono rfl (fun hd => ?_) hd)
    obtain ⟨h0, hrest⟩ := hd
    refine ⟨?_, hrest⟩
    rw [h0]
    exact (initialConf_liftWorld X hacc u.1 w _).symm
  · have h' : ∀ e : PlaneRun axes ((u.1.run w.1.1).at w.1.2.pattern),
        Admitted axes (X.readings axes goal) (u.1.run w.1.1) (liftWorld X hacc u.1 w).1 rfl e →
          (X.readings axes goal).goalRun _ _ e w.1.2.pattern := by
      have := h; simp only [composeT, hev, ↓reduceIte] at this; exact this
    refine ⟨rfl, ?_⟩
    simp only [hev, ↓reduceIte]
    refine fun hk e h0 hs hf hfl => h' e ⟨?_, hs, hf, hfl⟩
    rw [h0]
    exact (initialConf_liftWorld X hacc u.1 w _).symm

/-- The colours of the model with the program's colours are the program's palette. -/
theorem old_coloursAt (u : (composeT axes goal X).Algo)
    (w : (Plane.Compose.composeT axes goal X hacc).World) :
    (Plane.Compose.composeT axes goal X hacc).coloursAt u w =
      (composeT axes goal X).coloursAt u (liftWorld X hacc u.1 w) := by
  change (Plane.Compose.compose axes goal X).colours (Plane.Compose.uniformRun axes goal
    (X.readings axes goal) (X.admitsIdle axes goal hacc) u () w.1.1) = _
  rw [uniformRun_eq axes goal X hacc u w.1.1 w.2.1]
  rfl

/-- **An impossibility of the model with the program's colours holds here**: its instances are
instances of this model (with the program's colours). -/
theorem questionOnT_of_old (q : ℕ)
    (hold : QuestionOnT (Plane.Compose.composeT axes goal X hacc) (fun _ => True) .finite
      (Bound.atMost (fun _ => q)) .finite .finite) :
    QuestionOnT (composeT axes goal X) (fun _ => True) .finite (Bound.atMost (fun _ => q))
      .finite .finite := by
  rintro ⟨u, C, ⟨w₀, -, -⟩, hc, -, -, hs⟩
  apply hold
  let v : (Plane.Compose.composeT axes goal X hacc).World := ⟨w₀.1.base, w₀.2⟩
  refine ⟨u, C, ⟨v, ⟨Plane.Compose.composeT_admits X hacc u v, trivial⟩, trivial⟩,
    fun w _ => ?_, trivial, trivial, fun w _ => ?_⟩
  · show (Plane.Compose.composeT axes goal X hacc).coloursAt u w ≤ q
    rw [old_coloursAt]
    exact hc _ ⟨⟨trivial, trivial⟩, trivial⟩
  · exact solves_old_of_new axes goal X hacc u w (hs _ ⟨⟨trivial, trivial⟩, trivial⟩)

/-- **An impossibility of the model with the program's colours on the team `j` holds here.** -/
theorem questionOnT_exact_of_old (j q : ℕ)
    (hold : QuestionOnT (Plane.Compose.composeT axes goal X hacc) (fun _ => True) (Bound.exact j)
      (Bound.atMost (fun _ => q)) .finite .finite) :
    QuestionOnT (composeT axes goal X) (fun _ => True) (Bound.exact j) (Bound.atMost (fun _ => q))
      .finite .finite := by
  rintro ⟨u, C, ⟨w₀, ⟨-, hj₀⟩, -⟩, hc, -, -, hs⟩
  apply hold
  let v : (Plane.Compose.composeT axes goal X hacc).World := ⟨w₀.1.base, w₀.2⟩
  refine ⟨u, C, ⟨v, ⟨Plane.Compose.composeT_admits X hacc u v, hj₀⟩, trivial⟩,
    fun w hw => ?_, trivial, trivial, fun w hw => ?_⟩
  · show (Plane.Compose.composeT axes goal X hacc).coloursAt u w ≤ q
    rw [old_coloursAt]
    exact hc _ ⟨⟨trivial, hw.1.2⟩, trivial⟩
  · exact solves_old_of_new axes goal X hacc u w (hs _ ⟨⟨trivial, hw.1.2⟩, trivial⟩)

/-- A one-colour witness of the model with the program's colours is one here. -/
theorem covers_lift (u : (composeT axes goal X).Algo)
    (w : (Plane.Compose.composeT axes goal X hacc).World) :
    Covers (composeT axes goal X) .finite 0 u (liftWorld X hacc u.1 w) ∧
      (composeT axes goal X).coloursAt u (liftWorld X hacc u.1 w) =
        (Plane.Compose.composeT axes goal X hacc).coloursAt u w :=
  ⟨⟨trivial, trivial⟩, (old_coloursAt axes goal X hacc u w).symm⟩

/-- **A claim on the team `j`** from a program that solves every instance of that team. -/
theorem claimT_exact_of_solves (u : (composeT axes goal X).Algo) (j q : ℕ)
    (w₀ : (composeT axes goal X).World) (hw₀ : w₀.1.base.1 = j)
    (hc : ∀ w, (composeT axes goal X).coloursAt u w ≤ q)
    (hs : ∀ w : (composeT axes goal X).World, w.1.base.1 = j → (composeT axes goal X).Solves u w) :
    ClaimT (composeT axes goal X) (Bound.exact j) (Bound.atMost (fun _ => q)) .finite .finite :=
  ⟨u, 0, ⟨w₀, trivial, hw₀⟩, fun w _ => hc w, trivial, trivial, fun w hw => hs w hw.2⟩

end Transfers

/-- **A program that gathers in every event run solves every instance** of its team (the event
form of `solves_of_runs`): the initial colours and positions are the adversary's; every robot
starts waiting. -/
theorem solves_of_event_runs (axes : PlaneAxes) (goal : PlaneGoal) (X : Plane.Compose.Parts)
    {k : ℕ} (p : PlaneProgram axes k)
    (hu : ∀ j, TeamOk goal.team j → X.Admissible axes goal
      ((PlaneUniformProgram.ofProgram p).run j))
    (hev : (X.readings axes goal).events)
    (H : ∀ (F : Multiset P) (r : PlaneEventRun axes (p.at F)) (d : PlaneEventCrash r),
      (∀ m i, Frame.similarity ((show PlaneAdv k from r.adv m).frames i) ∈
        X.frames.group.frames) →
      AtMostFaulty (X.faults.budget axes k) d.crashed →
      (∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i) →
      X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt F)
    (w : (composeT axes goal X).World) (hw : w.1.base.1 = k)
    (hhalt : axes.terminate = false := by rfl) :
    (composeT axes goal X).Solves ⟨PlaneUniformProgram.ofProgram p, hu⟩ w := by
  obtain ⟨⟨⟨k', inst⟩, init⟩, hwf⟩ := w
  change k' = k at hw
  subst hw
  simp only [composeT, hev, ↓reduceIte]
  show ∀ (r : PlaneEventRun axes (((PlaneUniformProgram.ofProgram p).run k').at inst.pattern))
    (d : PlaneEventCrash r), EventAdmitted axes X ((PlaneUniformProgram.ofProgram p).run k')
      ⟨⟨k', inst⟩, init⟩ rfl r d →
        X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt inst.pattern
  rw [PlaneUniformProgram.run_ofProgram]
  intro r d had
  obtain ⟨-, hf, hb, hc, -⟩ := Compose.Parts.eventAdmitted.core had
  exact H _ r d (MobilityMatters.Assemble.Plane.Assumptions.Model.FramePersistence.guard_left
    (PlaneUnit.withUnit.left hf)) hb fun i hi T =>
    hc i hi (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ hhalt) r i) T

end MobilityMatters.Assemble.PlaneArbitraryLights.Compose
