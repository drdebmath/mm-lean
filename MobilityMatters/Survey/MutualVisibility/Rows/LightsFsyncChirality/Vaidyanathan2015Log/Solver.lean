module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsFsyncChirality
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsFsyncChirality.Vaidyanathan2015Log.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsFsyncChirality.Vaidyanathan2015Log.Phase0Correct
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsFsyncChirality.Vaidyanathan2015Log.Inj2
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsFsyncChirality.Vaidyanathan2015Log.AnchorSight
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsFsyncChirality.Vaidyanathan2015Log.RunBridge
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase1
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsFsync.Solver.CV.Phase2
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Decode

@[expose] public section

/-!
# Mutual visibility, Lights FSYNC rigid chirality: a 12-colour O(log N)-round solver ([Vaidyanathan2015Log])

Stub of hub task #1710 (split).  Status: STATED ONLY until proved.

The algorithmic core of [Vaidyanathan2015Log] Theorem 11 p. 10 (N ≥ 4 robots, 12 colours, FSYNC,
chirality, rigid, O(log N) rounds, collision-free, complete visibility) in the uniform model
`model_lights_fsync_chirality`: one team-free program (`model_lights_fsync_chirality.Algo`) and one
constant `C` such that on every admitted instance with at least 4 robots (injective start, FSYNC
rounds, chirality frames) the program uses at most 12 colours, its time (in rounds) is bounded and
at most `C * log2 (size w) + C` (size = number of distinct start points), and it meets the goal (no
collision at round ends, every pair mutually visible and every robot still from T on).  The row
`obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_at_model` follows from it (task #1710).
-/

/-!
## Proof (hub task #1741)

`u = Program.algo theRules`, the 12-colour program of `Program.lean` over the concrete rules
`theRules` (the phase rules of hub task #1886: [Sharma2016Complete] Theorem 4 p. 342, FSYNC,
`8` rounds), `C = 8`: time `8 ≤ 8 * log2 N + 8`.  The run bridge `RunBridge.run_stmt` (every
admitted run never collides, is still from round 8 and in strictly convex position there) gives the
goal from round 8 on (`goal_from`), the least time bound `≤ 8` and `Solves`.

| source | Lean name | status |
|---|---|---|
| [Vaidyanathan2015Log] Thm 11 p. 10 (12 colours, `O(log N)` rounds, `N ≥ 4`), through the 8-round program of [Sharma2016Complete] Thm 4 p. 342 | `vaidyanathan_solver_exists` | PROVED (with the subtask results #4000 `Phase0Correct.ph0Algo_correct`, #4001 `Inj2.inj2`, #4002 `AnchorSight.anchor_sight`, #4003 `RunBridge.run_stmt`) |
| concrete rules meet the phase contracts | `theRules_good` | PROVED |
| goal from round 8 | `goal_from` | PROVED |
| robots in strictly convex position see each other | `convex_sees` | PROVED |

The constant is a round count of the program, not a charge of the model.
-/
namespace MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.Solver

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- Opaque point robots in strictly convex position see each other. -/
theorem convex_sees {k : ℕ} {cfg : Config k} (h : ConvexIndependent ℝ cfg)
    (i j : Fin k) : SeesOpaque cfg i j := by
  intro l hli hlj hseg
  let s : Set (Fin k) := {a | a ≠ l}
  have hi : cfg i ∈ cfg '' s := ⟨i, Ne.symm hli, rfl⟩
  have hj : cfg j ∈ cfg '' s := ⟨j, Ne.symm hlj, rfl⟩
  exact (h s l (segment_subset_convexHull hi hj
    (openSegment_subset_segment ℝ _ _ hseg))) rfl

open MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The coding of the real pairs of Phase 1 ([Sharma2016Complete] §3.2, hub task #1944). -/
noncomputable def theCode : P1Code := Classical.choice p1_code_exists

open MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The **concrete rules**: Phase 0 and Phase 1 of #1886 verbatim, the Phase-2 rules chosen from
their realisability theorems. -/
noncomputable def theRules : Program.Rules where
  ph0 v := (ph0Rule v, 0)
  p1a := p1Step0
  p1b := p1Step1 theCode
  label := Classical.choose phase2_label
  scout := Classical.choose phase2_scout
  align := Classical.choose (phase2_align (Classical.choose phase2_decode)
    (Classical.choose_spec phase2_decode))
  anchor := Classical.choose phase2_anchor
  finish := Classical.choose phase2_finish

open MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- The concrete rules meet the phase contracts. -/
theorem theRules_good : theRules.Good where
  ph0 := Phase0Correct.ph0Algo_correct
  p1mid := fun _ r _ hs => (p1_first_round theCode r hs).injective
  p1 := fun _ r _ hs => p1_second_round theCode r (p1_first_round theCode r hs)
  label := Classical.choose_spec phase2_label
  scout := Classical.choose_spec phase2_scout
  align := Classical.choose_spec (phase2_align (Classical.choose phase2_decode)
    (Classical.choose_spec phase2_decode))
  anchor := Classical.choose_spec phase2_anchor
  finish := Classical.choose_spec phase2_finish

open MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV in
/-- **The goal from round 8 on**: no collision, every robot still and every pair mutually
visible from every round `T ≥ 8`. -/
theorem goal_from (k : ℕ) (pos : ℕ → Config k) (hinj : ∀ t, Function.Injective (pos t))
    (hstill : ∀ t, 8 ≤ t → ∀ i, pos t i = pos 8 i) (hconv : ConvexIndependent ℝ (pos 8))
    (T : ℕ) (hT : 8 ≤ T) :
    MobilityMatters.Assemble.Plane.mutualVisibilityFrom .terminating
      Finset.univ pos T := by
  refine ⟨fun t i _ j _ hij => (hinj t).ne hij, fun i _ t' ht' => ?_, fun t ht i _ j _ _ => ?_⟩
  · exact (hstill t' (hT.trans ht') i).trans (hstill T hT i).symm
  · have hpos : pos t = pos 8 := funext (hstill t (hT.trans ht))
    rw [hpos]
    exact convex_sees hconv i j

/-- **A 12-colour, O(log N)-round solver** ([Vaidyanathan2015Log] Theorem 11 p. 10): one uniform
program with at most 12 colours and one constant `C` that meet the goal of
`model_lights_fsync_chirality` on every admitted instance with at least 4 robots within
`C * log2 (size w) + C` rounds. -/
theorem vaidyanathan_solver_exists :
    ∃ u : model_lights_fsync_chirality.Algo, ∃ C : ℕ, ∀ w : model_lights_fsync_chirality.World,
      model_lights_fsync_chirality.admits u w → 4 ≤ model_lights_fsync_chirality.teamAt u w →
        model_lights_fsync_chirality.coloursAt u w ≤ 12 ∧
        model_lights_fsync_chirality.timeBounded u w ∧
        model_lights_fsync_chirality.time u w ≤
          C * Nat.log2 (model_lights_fsync_chirality.size w) + C ∧
        model_lights_fsync_chirality.Solves u w := by
  open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
  have hrun : Program.RunStmt theRules :=
    RunBridge.run_stmt theRules theRules_good Inj2.inj2 AnchorSight.anchor_sight
  open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
  · let p := Program.prog theRules
    let u := Program.algo theRules
    let R := parts_lights_fsync_chirality.readings axes_lights_fsync_chirality
      goal_lights_fsync_chirality
    have hnoev : ¬ R.events := by
      intro h
      have hh : PlaneScheduler.fsync = PlaneScheduler.async := h.1
      cases hh
    let runAt := Compose.uniformRun axes_lights_fsync_chirality goal_lights_fsync_chirality R
      (parts_lights_fsync_chirality.admitsIdle axes_lights_fsync_chirality
        goal_lights_fsync_chirality rfl) u
    have hrunAt (k : ℕ) (hk : 2 ≤ k) : runAt () k = ⟨k, p.run k, u.2 k hk⟩ :=
      dite_eq_left (show TeamOk goal_lights_fsync_chirality.team k from hk)
    refine ⟨u, 8, ?_⟩
    intro w _ hk
    change 4 ≤ w.val.1 at hk
    have hstart : Function.Injective w.val.2.start := w.property.2.2
    have hbound : Compose.TimeBound R (p.run w.val.1) w.val 8 := by
      intro h r hr T hE
      have hs : Schedule.IsFSync r.sched := hr.2.1
      have hT := (epochsBetween_fsync_iff (by omega : 0 < w.val.1) hs).mp hE
      obtain ⟨hinj, hstill, hconv⟩ := hrun _ (by omega) w.val.2 hstart r hr
      exact goal_from _ _ hinj hstill hconv T (by omega)
    let M := Compose.modelOf axes_lights_fsync_chirality goal_lights_fsync_chirality R
    change M.colours (runAt () w.val.1) ≤ 12 ∧ M.timeBounded (runAt () w.val.1) w ∧
      M.time (runAt () w.val.1) w ≤ 8 * Nat.log2 (model_lights_fsync_chirality.size w) + 8 ∧
      M.Solves (runAt () w.val.1) w
    rw [hrunAt _ (by omega)]
    simp only [M, Compose.modelOf, ite_eq_right hnoev]
    refine ⟨le_rfl, ⟨8, hbound⟩, ?_, trivial, ?_⟩
    · classical
      refine le_trans ?_ (Nat.le_add_left 8 _)
      rw [Compose.leastBound, dite_eq_left ⟨8, hbound⟩]
      exact Nat.find_min' _ hbound
    · intro h r hinit hs hfr hf
      obtain ⟨hinj, hstill, hconv⟩ := hrun _ (by omega) w.val.2 hstart r ⟨hinit, hs, hfr, hf⟩
      exact ⟨hinj, 8, fun i t ht => hstill t ht i, fun i j _ => convex_sees hconv i j⟩

end MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.Solver
