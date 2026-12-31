module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2017Logarithmic.Correct

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid: a 47-colour O(1)-epoch solver ([Sharma2021Constant])

Hub task #1738 (a piece of #1702).  Status: PROVED (see below).

The algorithmic core of [Sharma2021Constant] Theorem 1 p. 3 (O(1) epochs, O(1) colours, ASYNC,
rigid, collision-free; the 47 colours are those of Table 2 p. 32) in the uniform model
`model_lights_async_time`: one team-free program (`model_lights_async_time.Algo`) and one constant
`C` such that on every admitted instance (every team, injective start, every admitted ASYNC rigid
event run, robots possibly seen mid-move, no axis agreement) the program uses at most 47 colours,
its time (in epochs) is bounded and at most `C`, and it meets the goal (no collision at any event
time, every pair mutually visible, every robot still from T on).  The row
`obligation_Sharma2021Constant_lights_async_time_3_at_model` follows from it (task #1702).
-/

/-!
**Status (30 Dec 2026): PROVED**, by our own 15-colour program with a constant number of epochs
(`Sharma2017Logarithmic/Protocol.lean`, correctness in `Sharma2017Logarithmic/Correct.lean`), **not**
by the printed 47-colour algorithm of [Sharma2021Constant].  The program is uniform, but it is not
computable: its targets are chosen with the axiom of choice (`Protocol.generic`).

| source | Lean name | status |
|---|---|---|
| [Sharma2021Constant] Theorem 1 p. 3, the bound (at most 47 colours, O(1) epochs) | `constant_solver_exists` | PROVED (own program: 15 colours, 15 epochs) |
| the assembly at the model, from safety and progress on abstract runs | `constant_solver_of_stmts` | PROVED (CONDITIONAL: `SafeStmt`, `ProgressStmt`; both proved in `Correct.lean`) |
| the printed algorithm of [Sharma2021Constant] (Table 2 p. 32) | none | NOT STATED |

The assembly repeats `Protocol.solver_of_stmts` and keeps the bound `C` that its proof reaches
before it is weakened to `C * log2 n + C`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2021Constant.Solver

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Plane Sharma2017Logarithmic.Protocol
  MobilityMatters.Survey.MutualVisibility.Lights.Sharma2016Complete.ProtocolTwo in
/-- **The solver from the two statements on abstract runs** (CONDITIONAL: `SafeStmt`,
`ProgressStmt`), with the constant time bound: the constant `C` of `ProgressStmt` serves every
team. -/
theorem constant_solver_of_stmts (hS : SafeStmt) (hP : ProgressStmt) :
    ∃ u : model_lights_async_time.Algo, ∃ C : ℕ, ∀ w : model_lights_async_time.World,
      model_lights_async_time.admits u w →
        model_lights_async_time.coloursAt u w ≤ 47 ∧
        model_lights_async_time.timeBounded u w ∧
        model_lights_async_time.time u w ≤ C ∧
        model_lights_async_time.Solves u w := by
  obtain ⟨τ, hτ⟩ := generic
  obtain ⟨C, hP⟩ := hP
  refine ⟨algo τ, C, ?_⟩
  rintro ⟨⟨k, inst⟩, hwf⟩ -
  have hT : TeamOk goal_lights_async_time.team k := hwf.1
  have hk : 2 ≤ k := hT
  have hinj : Function.Injective inst.start := hwf.2.2
  have hev : (parts_lights_async_time.readings axes_lights_async_time
      goal_lights_async_time).events := ⟨rfl, rfl⟩
  have hrun : Compose.uniformRun axes_lights_async_time goal_lights_async_time
      (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
      (parts_lights_async_time.admitsIdle axes_lights_async_time
        goal_lights_async_time rfl) (algo τ) () k =
      ⟨k, (prog τ).run k, (algo τ).2 k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  have hsafe : ∀ (r : Sharma2017Logarithmic.Protocol.Run τ k inst) (d : PlaneEventCrash r), RunAdmitted inst r d →
      ∀ t, NoCollisionOn Finset.univ (r.posAt t) := fun r d hadm t i _ j _ hij h =>
    hij (hS τ hτ k inst.start hk hinj _ (isRun_abs hτ hadm) t h)
  have hprog : ∀ (r : Sharma2017Logarithmic.Protocol.Run τ k inst) (d : PlaneEventCrash r), RunAdmitted inst r d →
      ∀ T, r.EpochsOn d.crashedᶜ C 0 T →
        (∀ i, Survey.MutualVisibility.StoppedFrom r.posAt i T) ∧
          ∀ t ≥ T, SeeEachOtherOn Finset.univ (r.posAt t) := by
    intro r d hadm T hTe
    obtain ⟨h1, h2⟩ := hP τ hτ k inst.start hk hinj _ (isRun_abs hτ hadm) T (epoch_abs hadm hTe)
    refine ⟨fun i t ht => congrFun (h1 t ht) i, fun t ht i _ j _ hij => ?_⟩
    have h3 : r.posAt t = r.posAt T := h1 t ht
    rw [h3]
    exact h2 i j hij
  have htb : (parts_lights_async_time.events axes_lights_async_time).timeBound k
      ((prog τ).run k) ⟨k, inst⟩ C := by
    intro h r d hadm T hTe
    obtain ⟨hst, hsee⟩ := hprog r d hadm T hTe
    show (∀ t, NoCollisionOn Finset.univ (r.posAt t)) ∧
      (∀ i ∈ Finset.univ, Survey.MutualVisibility.StoppedFrom r.posAt i T) ∧
        ∀ t ≥ T, SeeEachOtherOn Finset.univ (r.posAt t)
    exact ⟨hsafe r d hadm, fun i _ => hst i, hsee⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (parts_lights_async_time.readings axes_lights_async_time
        goal_lights_async_time).colours
      (Compose.uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time
          goal_lights_async_time rfl) (algo τ) () k).2.1.c ≤ 47
    rw [hrun]
    exact (prog_c τ).2.trans (by norm_num)
  · show (Compose.modelOf axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time
          goal_lights_async_time)).timeBounded
      (Compose.uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time
          goal_lights_async_time rfl) (algo τ) () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left hev]
    exact ⟨C, htb⟩
  · show (Compose.modelOf axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time
          goal_lights_async_time)).time
      (Compose.uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time
          goal_lights_async_time rfl) (algo τ) () k) ⟨⟨k, inst⟩, hwf⟩ ≤ C
    rw [hrun]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left hev]
    classical
    unfold Compose.leastBound
    have hex : ∃ m, (parts_lights_async_time.readings axes_lights_async_time
        goal_lights_async_time).ev.timeBound k ((prog τ).run k) ⟨k, inst⟩ m := ⟨C, htb⟩
    rw [dite_eq_left hex]
    exact Nat.find_min' _ htb
  · show (Compose.modelOf axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time
          goal_lights_async_time)).Solves
      (Compose.uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time
          goal_lights_async_time rfl) (algo τ) () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left hev]
    intro h r d hadm
    obtain ⟨T, hTe⟩ := epochs_exist hadm C 0
    obtain ⟨hst, hsee⟩ := hprog r d hadm T hTe
    show mutualVisibilityHolds .terminating r.posAt
    exact mutualVisibilityHolds_iff.2 ⟨T, hsafe r d hadm, fun i _ => hst i, hsee⟩

/-- **A 47-colour, O(1)-epoch solver** ([Sharma2021Constant] Theorem 1 p. 3, Table 2 p. 32):
one uniform program with at most 47 colours and one constant `C` that meet the goal of
`model_lights_async_time` on every admitted instance within `C` epochs. -/
theorem constant_solver_exists :
    ∃ u : model_lights_async_time.Algo, ∃ C : ℕ, ∀ w : model_lights_async_time.World,
      model_lights_async_time.admits u w →
        model_lights_async_time.coloursAt u w ≤ 47 ∧
        model_lights_async_time.timeBounded u w ∧
        model_lights_async_time.time u w ≤ C ∧
        model_lights_async_time.Solves u w := by
  exact constant_solver_of_stmts Sharma2017Logarithmic.Correct.safe
    Sharma2017Logarithmic.Correct.progress

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2021Constant.Solver
