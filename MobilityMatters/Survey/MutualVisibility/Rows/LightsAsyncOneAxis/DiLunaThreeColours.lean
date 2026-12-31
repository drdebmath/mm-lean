module

public import MobilityMatters.Formalization.Bound.MutualVisibility.LightsAsyncOneAxis
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Assemble
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Epochs
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Progress
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.MutualVisibility.Shared.TwostartInjective

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC non-rigid one axis: [DiLuna2017Mutual] Theorem 1.2(d), three colours suffice (every team size)

Hub task #1861.  Status: PROVED.

The row `obligation_DiLuna2017Mutual_lights_async_one_axis_0` is `ClaimT
model_lights_async_one_axis finite (atMost 3) finite finite`: some program of the model uses at
most three colours and meets the goal (no collision at any event time, eventually every two robots
see each other and every robot is still) on **every** admitted instance.  The team class is
`finite`, so every admitted team counts, the two-robot teams included (worlds have `2 ≤ n`).

**Which program proves it.**  [DiLuna2017Mutual] Theorem 1.2(d) p. 6 ("Mutual Visibility is
solvable without collisions by Non-Rigid robots ... (d) with 3 colors in ASynch, if the robots agree
on the direction of one coordinate axis") and Theorem 5.2 p. 47 state that a three-colour solver
exists in this setting; the paper proves it with its own algorithm (interior depletion, then
`Contain`).  That algorithm is **not** formalised here.  The row is proved with the three-colour
program of [Poudel2021FaultTolerant] §5 (f = 0), `ProgramNC.poudelAlgoNC` (Algorithm 3 with the
North-cone cap of Algorithm 4; hub tasks #1705, #1722), which works in the same model (ASYNC,
non-rigid, one common axis, lights, opaque point robots, no collision, termination).  This proves
the row as stated because the row is an existence statement over the programs of the model: it
names no algorithm, only the palette (at most 3) and the goal.  What is *not* proved is that
DiLuna's own algorithm is correct (and none of its further properties, e.g. the final convex
position).

**Every team size.**  `Solver.three_colour_solver_exists` (#1722) is stated for teams of at least
three robots.  In its proof the hypothesis `3 ≤ k` is used in one place only, the final mutual
visibility (`ProgressVisibleNC.visible_of_halted`); safety (`SafetyNC.safety_of_gruleNC`),
termination within `2 (3 k + 1)` epochs (`Progress.pg_count`, `Progress.pg_pot_le`) and stillness
(`ProgressCoreNC.halts_final`, `ProgressCoreNC.final_stays`) hold for every `k`.  For `k ≤ 2`
mutual visibility holds in every configuration: a robot blocking the sight between two robots is a
third robot (`seeEachOther_of_le_two`).  So the same program, unchanged, meets the goal for two
robots too (`progress_all_teams`), with the same epoch bound, and the assembly of `Solver.assembleNC`
goes through for every admitted world (`three_colour_solver_all_teams`).  No Poudel file is
edited.

| source | Lean name | status |
|---|---|---|
| [DiLuna2017Mutual] Thm 1.2(d) p. 6, Thm 5.2 p. 47: 3 colours suffice, ASYNC non-rigid, one axis; the row at the model | `obligation_DiLuna2017Mutual_lights_async_one_axis_0_discharged` | PROVED (by the program of [Poudel2021FaultTolerant], not by the algorithm of [DiLuna2017Mutual]) |
| the algorithm of [DiLuna2017Mutual] §5 (interior depletion, `Contain`) and its analysis | — | NOT FORMALISED |
| [Poudel2021FaultTolerant] Thm 1.1 p. 118, Lemma 5.7 p. 132 (f = 0) for every admitted team (2 ≤ n): at most 3 colours, goal met, at most `10 n + 10` epochs | `three_colour_solver_all_teams` | PROVED |
| safety, and termination, stillness, mutual visibility within `10 k + 10` epochs, for every `k` | `safety_all_teams`, `progress_all_teams` | PROVED |
| at most two robots always see each other | `seeEachOther_of_le_two` | PROVED |
| a two-robot instance of the model (non-vacuity; the two-robot case is covered) | `twoWorld` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.DiLunaThreeColours

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC

/-- **At most two robots always see each other**: a robot on the open segment between two
robots is a third robot, and a team of at most two has none. -/
theorem seeEachOther_of_le_two {k : ℕ} (hk : k ≤ 2) (c : Config k) :
    SeeEachOtherOn Finset.univ c := by
  intro i _ j _ hij l hli hlj
  exfalso
  have h1 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have h2 : (l : ℕ) ≠ i := fun h => hli (Fin.ext h)
  have h3 : (l : ℕ) ≠ j := fun h => hlj (Fin.ext h)
  have h4 := i.isLt
  have h5 := j.isLt
  have h6 := l.isLt
  omega

/-- **No collision** on every admitted event run of `poudelProgNC`, for every team size
(`SafetyNC.safety_of_gruleNC` has no team hypothesis). -/
theorem safety_all_teams (k : ℕ) (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) :
    ∀ t, NoCollisionOn Finset.univ (r.posAt t) :=
  Poudel2021FaultTolerant.SafetyNC.safety_of_gruleNC inst hinj r d hadm
    (Poudel2021FaultTolerant.BridgeNC.compute_gruleNC inst r d hadm)

/-- **Termination, stillness and mutual visibility within `10 k + 10` epochs** for `poudelProgNC`,
for every team size: `Progress.progress` for `3 ≤ k`; for `k ≤ 2` the same termination count and,
for the visibility, `seeEachOther_of_le_two`. -/
theorem progress_all_teams (k : ℕ) (inst : PlaneInstance k)
    (hinj : Function.Injective inst.start) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (T : ℕ) (hT : r.EpochsOn d.crashedᶜ (10 * k + 10) 0 T) :
    (∀ i, Survey.MutualVisibility.StoppedFrom r.posAt i T) ∧
      ∀ t ≥ T, SeeEachOtherOn Finset.univ (r.posAt t) := by
  by_cases hk : 3 ≤ k
  · exact Poudel2021FaultTolerant.Progress.progress k inst hk hinj r d hadm T hT
  have hstep : Poudel2021FaultTolerant.ProgressCoreNC.StepRule r :=
    Poudel2021FaultTolerant.BridgeNC.compute_gruleNC inst r d hadm
  have hall : ∀ i, ∃ t < T, r.HaltsAt t i := by
    have h6 : r.EpochsOn d.crashedᶜ (2 * (3 * k + 1)) 0 T :=
      PlaneEventRun.EpochsOn.mono (by omega) hT
    rcases Poudel2021FaultTolerant.Progress.pg_count inst hinj r d hadm hstep (3 * k + 1) 0 T h6
      with h | h
    · exact h
    · exfalso
      have := Poudel2021FaultTolerant.Progress.pg_pot_le r T
      omega
  refine ⟨fun i => ?_, fun t _ => seeEachOther_of_le_two (by omega) _⟩
  obtain ⟨t0, ht0, hh⟩ := hall i
  have hf := Poudel2021FaultTolerant.ProgressCoreNC.halts_final inst r d hadm hstep hh
  intro t' ht'
  rw [Poudel2021FaultTolerant.ProgressCoreNC.final_stays inst r d hadm hstep
      (show t0 ≤ t' by omega) i hf,
    Poudel2021FaultTolerant.ProgressCoreNC.final_stays inst r d hadm hstep
      (show t0 ≤ T by omega) i hf]

/-- **The three-colour solver on every admitted instance** ([Poudel2021FaultTolerant] Theorem 1.1
p. 118, Lemma 5.7 p. 132 with f = 0, here for every team of the model, two robots included): the
program `poudelAlgoNC` uses at most three colours, meets the goal, has a bounded epoch count and
finishes within `10 * size + 10` epochs on every admitted world.  Copy of `Solver.assembleNC`
(#1722) without its hypothesis `3 ≤ team`, over `safety_all_teams` and `progress_all_teams`. -/
theorem three_colour_solver_all_teams :
    ∀ w : model_lights_async_one_axis.World,
      model_lights_async_one_axis.admits poudelAlgoNC w →
        model_lights_async_one_axis.coloursAt poudelAlgoNC w ≤ 3 ∧
        model_lights_async_one_axis.Solves poudelAlgoNC w ∧
        model_lights_async_one_axis.timeBounded poudelAlgoNC w ∧
        model_lights_async_one_axis.time poudelAlgoNC w ≤
          10 * model_lights_async_one_axis.size w + 10 := by
  rintro ⟨⟨k, inst⟩, hwf⟩ -
  have hT : TeamOk goal_lights_async_one_axis.team k := hwf.1
  have hinj : Function.Injective inst.start := hwf.2.2
  have hev : (parts_lights_async_one_axis.readings axes_lights_async_one_axis
      goal_lights_async_one_axis).events := ⟨rfl, rfl⟩
  have hrun : Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
      (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
      (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
        goal_lights_async_one_axis rfl) poudelAlgoNC () k =
      ⟨k, poudelProgNC.run k, poudelAlgoNC.2 k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  have htb : (parts_lights_async_one_axis.events axes_lights_async_one_axis).timeBound k
      (poudelProgNC.run k) ⟨k, inst⟩ (10 * k + 10) := by
    intro h r d hadm T hTe
    obtain ⟨hst, hsee⟩ := progress_all_teams k inst hinj r d hadm T hTe
    show (∀ t, NoCollisionOn Finset.univ (r.posAt t)) ∧
      (∀ i ∈ Finset.univ, Survey.MutualVisibility.StoppedFrom r.posAt i T) ∧
        ∀ t ≥ T, SeeEachOtherOn Finset.univ (r.posAt t)
    exact ⟨safety_all_teams k inst hinj r d hadm, fun i _ => hst i, hsee⟩
  have hsz : (Finset.univ.image inst.start).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (parts_lights_async_one_axis.readings axes_lights_async_one_axis
        goal_lights_async_one_axis).colours
      (Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
        (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
          goal_lights_async_one_axis rfl) poudelAlgoNC () k).2.1.c ≤ 3
    rw [hrun]
    show poudelProgNC.c ≤ 3
    exact le_of_eq poudelProgNC_c
  · show (Compose.modelOf axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis
          goal_lights_async_one_axis)).Solves
      (Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
        (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
          goal_lights_async_one_axis rfl) poudelAlgoNC () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left hev]
    intro h r d hadm
    obtain ⟨T, hTe⟩ :=
      Poudel2021FaultTolerant.Epochs.epochs_exist k _ _ r d hadm (10 * k + 10)
    obtain ⟨hst, hsee⟩ := progress_all_teams k inst hinj r d hadm T hTe
    show mutualVisibilityHolds .terminating r.posAt
    exact mutualVisibilityHolds_iff.2
      ⟨T, safety_all_teams k inst hinj r d hadm, fun i _ => hst i, hsee⟩
  · show (Compose.modelOf axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis
          goal_lights_async_one_axis)).timeBounded
      (Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
        (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
          goal_lights_async_one_axis rfl) poudelAlgoNC () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left hev]
    exact ⟨10 * k + 10, htb⟩
  · show (Compose.modelOf axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis
          goal_lights_async_one_axis)).time
      (Compose.uniformRun axes_lights_async_one_axis goal_lights_async_one_axis
        (parts_lights_async_one_axis.readings axes_lights_async_one_axis goal_lights_async_one_axis)
        (parts_lights_async_one_axis.admitsIdle axes_lights_async_one_axis
          goal_lights_async_one_axis rfl) poudelAlgoNC () k) ⟨⟨k, inst⟩, hwf⟩ ≤
        10 * (Finset.univ.image inst.start).card + 10
    rw [hrun, hsz]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left hev]
    exact Poudel2021FaultTolerant.Assemble.as_leastBound_le htb

/-- The start of two robots at `(0,0)` and `(1,0)`. -/
noncomputable def twoStart : MobilityMatters.Plane.Config 2 :=
  fun i => ((i : ℕ) : ℝ) • (EuclideanSpace.single 0 1 : MobilityMatters.Plane.P)

/-- The two starting points are distinct. -/
theorem twoStart_injective : Function.Injective twoStart :=
  MobilityMatters.Survey.MutualVisibility.Shared.injective_of_eq_smul twoStart fun _ => rfl

/-- A well-formed world of the model with two robots: the non-vacuity witness of the row, and an
instance of the two-robot case the row covers. -/
noncomputable def twoWorld : (MobilityMatters.Assemble.Plane.Compose.compose
    MobilityMatters.Survey.MutualVisibility.Models.axes_lights_async_one_axis
    MobilityMatters.Survey.MutualVisibility.Models.goal_lights_async_one_axis
    MobilityMatters.Survey.MutualVisibility.Models.parts_lights_async_one_axis).World :=
  ⟨⟨2, ⟨twoStart, 0⟩⟩, ⟨(by decide : 2 ≤ 2), trivial, twoStart_injective⟩⟩

/-- [DiLuna2017Mutual] Theorem 1.2(d) p. 6, Theorem 5.2 p. 47: three colours suffice for mutual
visibility of non-rigid ASYNC robots that agree on one axis, for every team (`finite` class: every
admitted instance, two robots included).  Proved by the three-colour program of
[Poudel2021FaultTolerant] (`poudelAlgoNC`), not by the algorithm of [DiLuna2017Mutual]: the row asks
for some program of the model with at most three colours that meets the goal on every admitted
instance. -/
theorem obligation_DiLuna2017Mutual_lights_async_one_axis_0_discharged :
    Claims.mutual_visibility.obligation_DiLuna2017Mutual_lights_async_one_axis_0_at_model := by
  refine ⟨poudelAlgoNC, 0, ⟨twoWorld, ?_⟩,
    fun w hw => (three_colour_solver_all_teams w hw.1).1, trivial, trivial,
    fun w hw => (three_colour_solver_all_teams w hw.1).2.1⟩
  exact ⟨MobilityMatters.Assemble.Plane.Compose.composeT_admits _ rfl poudelAlgoNC twoWorld,
    trivial⟩

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.DiLunaThreeColours
