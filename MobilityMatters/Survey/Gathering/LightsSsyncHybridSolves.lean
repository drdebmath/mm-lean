module

public import MobilityMatters.Variants.Gathering.LightsSsyncHybridNative
public import MobilityMatters.Variants.Gathering.LightsSsyncHybridEntry
public import MobilityMatters.Variants.Gathering.LightsSsyncHybridReduce
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LightsSsync
public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# gathering/lights-ssync: two colours suffice over the generated model (hub task 915)

[Terai2023Gathering] Theorem 5 (p.20) over `model_lights_ssync`: the hybrid program
(`hybridPlaneAlgorithm e` with the pre-rule of `exists_reducer`), uniform across teams, meets
the goal on every admitted instance. Assembly: chirality frames give `det = 1`
(`mem_chiralityFrames_similarity`), `native_isHybridStep` turns native rounds into
`IsHybridStep` rounds, `exists_reducer` reaches `Inv ∨ SingletonA`, `hybrid_gathers_of_entry`
on the shifted run gathers. Patterns: `TwoColourAwareSolves.algorithm_solves`,
`FcomSsyncTeraiRun.terai_claim` (ClaimT over every team).
-/

namespace MobilityMatters.Survey.Gathering.LightsSsyncHybrid

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Problems MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.TwoColourAwareNative
open MobilityMatters.Variants.Gathering.TwoColourProgram

/-- The conclusion of `exists_reducer` for a global rule `D`. -/
def Reduces (D : GlobalRule) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (σ : RoundSchedule (Fin n)), IsSSync σ →
    ∀ (cfg : ℕ → Variants.Gathering.TwoColourProgram.Config n) (τ : ℕ → Fin n → ℝ),
      (∀ t, IsHybridStep D 1 (σ t) (τ t) (cfg t) (cfg (t + 1))) →
      (∀ i, (cfg 0 i).2 = A) →
      ∃ T, Inv (cfg T) ∨ SingletonA (cfg T)

/-- **Every fault-free fair SSYNC run of the hybrid program with chirality frames from the
all-A start gathers**: the pre-rule reaches `Inv ∨ SingletonA` (`Reduces`), and Algorithm 1
gathers from there (`hybrid_gathers_of_entry`, on the shifted run). -/
theorem run_gathers {k : ℕ} (hk : 3 ≤ k) {e : LocalRule} {D : GlobalRule}
    (hE : Equivariant e D) (hred : Reduces D)
    (ex : Execution (PlaneAlgo.system axes_lights_ssync (hybridPlaneAlgorithm e k))
      (PlaneAlgo.algorithm axes_lights_ssync (hybridPlaneAlgorithm e k)))
    (hs : IsSSync ex.sched) (hdet : ∀ t i, ((ex.adv t).frames i).R.det = 1)
    (hA0 : ∀ i, (ex.conf 0 i).1.2 = A) :
    ∃ T g, ∀ t ≥ T, ∀ i, (ex.conf t i).1.1 = g := by
  haveI : NeZero k := ⟨by omega⟩
  have hstep : ∀ t, IsHybridStep D 1 (ex.sched t) (ex.adv t).travel
      (fun i => (ex.conf t i).1) (fun i => (ex.conf (t + 1) i).1) := by
    intro t
    rw [ex.step_eq t]
    exact native_isHybridStep hE (ex.sched t) (ex.adv t) (hdet t) (ex.conf t)
  obtain ⟨T, hT⟩ := hred k hk ex.sched hs (fun t i => (ex.conf t i).1)
    (fun t => (ex.adv t).travel) hstep hA0
  have hfair : RoundSchedule.Fair (fun s => ex.sched (T + s)) := by
    intro i s
    obtain ⟨t', ht', hi⟩ := hs.2 i (T + s)
    refine ⟨t' - T, by omega, ?_⟩
    show i ∈ ex.sched (T + (t' - T))
    rw [show T + (t' - T) = t' by omega]
    exact hi
  obtain ⟨T', g, hg⟩ := hybrid_gathers_of_entry (D := D) (σ := fun s => ex.sched (T + s)) hfair
    (fun s i => (ex.conf (T + s) i).1) (fun s => (ex.adv (T + s)).travel)
    (fun s => hstep (T + s)) hT
  refine ⟨T + T', g, fun t ht i => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have := hg (T' + d) (by omega) i
  rw [show T + T' + d = T + (T' + d) by omega]
  exact this

/-- The hybrid program, team-free (it reads the view through `reindexPlaneView`). -/
noncomputable def hybProg (e : LocalRule) : PlaneUniformProgram axes_lights_ssync :=
  PlaneProgram.ofAlgo (hybridPlaneAlgorithm e 0)

/-- Run by `k` robots on any pattern, the team-free program is `hybridPlaneAlgorithm e k`. -/
theorem hybProg_at (e : LocalRule) (k : ℕ) (F : Multiset P) :
    ((hybProg e).run k).at F = hybridPlaneAlgorithm e k := rfl

/-- The hybrid program as an algorithm of the generated model. -/
noncomputable def hybAlgo (e : LocalRule) :
    Compose.UniformAlgo (parts_lights_ssync.readings axes_lights_ssync goal_lights_ssync)
      goal_lights_ssync :=
  ⟨hybProg e, Compose.Parts.uniform_admissible parts_lights_ssync axes_lights_ssync
    goal_lights_ssync rfl (hybProg e)⟩

theorem hybAlgo_run (e : LocalRule) (k : ℕ) (hk : TeamOk goal_lights_ssync.team k) :
    Compose.uniformRun axes_lights_ssync goal_lights_ssync
      (parts_lights_ssync.readings axes_lights_ssync goal_lights_ssync)
      (parts_lights_ssync.admitsIdle axes_lights_ssync goal_lights_ssync rfl) (hybAlgo e) () k =
      ⟨k, (hybProg e).run k, Compose.Parts.uniform_admissible parts_lights_ssync axes_lights_ssync
        goal_lights_ssync rfl (hybProg e) k hk⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left_of_eq_true (eq_true hk)

/-- The hybrid program solves every instance of the model (every team of at least three robots,
every start, frames of common chirality, fair SSYNC, non-rigid moves). -/
theorem hybAlgo_solves {e : LocalRule} {D : GlobalRule} (hE : Equivariant e D)
    (hred : Reduces D)
    (w : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).World) :
    (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Solves
      (Compose.uniformRun axes_lights_ssync goal_lights_ssync
        (parts_lights_ssync.readings axes_lights_ssync goal_lights_ssync)
        (parts_lights_ssync.admitsIdle axes_lights_ssync goal_lights_ssync rfl) (hybAlgo e) ()
        w.1.1) w := by
  rw [hybAlgo_run e _ w.2.1]
  refine ⟨rfl, ?_⟩
  intro h ex he0 hs hfr hfl
  have hnf : NoFaults ex := (Compose.Parts.none_holdsRun parts_lights_ssync ex rfl).1 hfl
  have hk : 3 ≤ w.1.1 := w.2.1
  have hfr' : ∀ t i, ((ex.adv t).frames i).similarity ∈ Common.Plane.chiralityFrames := hfr
  have hA0 : ∀ i, ((ex.toExecution hnf).conf 0 i).1.2 = A := by
    intro i
    show ((ex.conf 0 i).1).2 = A
    rw [he0]
    rfl
  exact run_gathers hk hE hred (ex.toExecution hnf) hs
    (fun t i => mem_chiralityFrames_similarity.mp (hfr' t i)) hA0

theorem hybrid_claimT :
    ClaimT model_lights_ssync Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite
      Bound.finite := by
  obtain ⟨e, D, hE, hred⟩ := exists_reducer
  let inst : PlaneInstance 3 := ⟨fun _ => 0, 0⟩
  let w₀ : model_lights_ssync.World := ⟨⟨3, inst⟩, ⟨by change 3 ≤ 3; omega, trivial, trivial⟩⟩
  refine ⟨hybAlgo e, 0, ⟨w₀, Compose.composeT_admits parts_lights_ssync rfl (hybAlgo e) w₀,
    trivial⟩, ?_, trivial, trivial, ?_⟩
  · intro w _
    show (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).colours
      (Compose.uniformRun axes_lights_ssync goal_lights_ssync
        (parts_lights_ssync.readings axes_lights_ssync goal_lights_ssync)
        (parts_lights_ssync.admitsIdle axes_lights_ssync goal_lights_ssync rfl) (hybAlgo e) ()
        w.1.1) ≤ 2
    rw [hybAlgo_run e _ w.2.1]
    show 2 ≤ 2
    exact le_refl 2
  · intro w _
    exact hybAlgo_solves hE hred w

end MobilityMatters.Survey.Gathering.LightsSsyncHybrid
