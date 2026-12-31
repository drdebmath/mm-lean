module

public import MobilityMatters.Survey.MutualVisibility.Rows.FatFsync.Alsaedi.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.FatFsync.Alsaedi.Safety
public import MobilityMatters.Survey.MutualVisibility.Rows.FatFsync.Alsaedi.Progress
public import MobilityMatters.Survey.MutualVisibility.Rows.FatFsync.Alsaedi.Sight

@[expose] public section

/-!
# Fat robots, FSYNC (Alsaedi route): the model-level 2-colour O(n)-round solver

Hub task #5728 (piece of #925, Contract A approved 21 Dec 2026).  Status: PROVED.
The program is `alProg` (rules R1, R0, B, X of `Alsaedi/Program.lean`), an own program after
[Alsaedi2022Fat], not the paper's algorithm; frames are chosen by the adversary every round.

Assembly: an admitted engine run is a global run of its start (`engine_isRun`); every round is
swept-free (`swept_run`); all robots are Red by round `C₁ * k + C₁` (`all_red`) and all pairs see each
other at most `C₂ * k + C₂` rounds later (`sight_after`).  So `C = C₁ + C₂`, with `size w = k` because
a fat start is injective.  The goal asks for mutual boundary sight once, not for stillness.
Definitions: `Alsaedi/Program.lean` (own 2-colour program `alProg`, global runs `IsRun`).

| source | Lean name | status |
|---|---|---|
| [Alsaedi2022Fat] §1 p. 3 (2 colours, O(n) rounds, no collision), own program `alProg` in `model_fat_fsync_alsaedi` | `alsaedi_solver_exists` | PROVED |
| every admitted run is collision-free and reaches mutual sight within `C * k + C` rounds | `run_goal` | PROVED |
| `alProg` as an algorithm of the model; two robots at `(0,0)`, `(4,0)` are an admitted instance | `alAlgo`, `twoWorld` (with `fat_two`) | DEFINED (`fat_two` PROVED) |
-/

namespace MobilityMatters.Survey.MutualVisibility.FatFsync.Alsaedi

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- `alProg` as an algorithm of `model_fat_fsync_alsaedi` (admitted on every team). -/
noncomputable def alAlgo : model_fat_fsync_alsaedi.Algo :=
  ⟨alProg, fun _ hk => ⟨Common.lightConstraint_both _, fun _ _ _ _ => rfl, hk⟩⟩

open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- **Every admitted run meets the goal by a round linear in `k`**: it is swept-free in every round
(`swept_run`), and all robots see each other in some round `T ≤ C * k + C` (`all_red`,
`sight_after`). -/
theorem run_goal : ∃ C : ℕ, ∀ (k : ℕ), 2 ≤ k → ∀ (w : PlaneInstance k), FatConfig w.start →
    ∀ (e : PlaneRun axes_fat_fsync_alsaedi ((alProg.run k).at w.pattern)),
    Compose.Admitted (parts_fat_fsync_alsaedi.readings axes_fat_fsync_alsaedi
      goal_fat_fsync (some .touchAllowed)) _ rfl w e →
    CollisionFreeRun .touchAllowed (fun t i => (show P from (e.conf t i).1.1)) ∧
    ∃ T ≤ C * k + C, ∀ i j, i ≠ j →
      SeesFatBoundary (fun i => (show P from (e.conf T i).1.1)) i j := by
  obtain ⟨C₁, h₁⟩ := all_red
  obtain ⟨C₂, h₂⟩ := sight_after
  refine ⟨C₁ + C₂, fun k hk w hw e he => ?_⟩
  have hr := engine_isRun w e he
  obtain ⟨T₀, hT₀, hred⟩ := h₁ k _ hk hw _ hr
  obtain ⟨T, -, hT, hsee⟩ := h₂ k _ hk hw _ hr T₀ hred
  exact ⟨fun t => swept_run hw hr t, T, by nlinarith, hsee⟩

open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- Two robots at `(0,0)` and `(4,0)` are a fat configuration. -/
theorem fat_two : FatConfig (![!₂[0, 0], !₂[4, 0]] : Config 2) := by
  have h : dist (!₂[0, 0] : P) !₂[4, 0] = 4 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num [Real.dist_eq]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change 2 ≤ dist (!₂[0, 0] : P) !₂[4, 0]
    rw [h]; norm_num
  · change 2 ≤ dist (!₂[4, 0] : P) !₂[0, 0]
    rw [dist_comm, h]; norm_num
  · exact (hij rfl).elim

open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
/-- The admitted instance of two robots at `(0,0)` and `(4,0)` (non-vacuity). -/
noncomputable def twoWorld : model_fat_fsync_alsaedi.World :=
  ⟨⟨2, { start := ![!₂[0, 0], !₂[4, 0]], pattern := 0 }⟩,
    ⟨le_rfl, fat_two, FatConfig.injective fat_two⟩⟩

/-- **A 2-colour `O(n)`-round solver of `model_fat_fsync_alsaedi`** (own program `alProg` after
[Alsaedi2022Fat]): one uniform program, admitted on some instance, and one constant `C` such that
on every admitted instance it uses at most 2 colours, its time is bounded and at most
`C * size w + C` rounds, and it meets the goal (collision-free under `.touchAllowed`, mutual
boundary sight once). -/
theorem alsaedi_solver_exists :
    ∃ u : model_fat_fsync_alsaedi.Algo, ∃ C : ℕ, (∃ w, model_fat_fsync_alsaedi.admits u w) ∧
      ∀ w, model_fat_fsync_alsaedi.admits u w →
        model_fat_fsync_alsaedi.coloursAt u w ≤ 2 ∧ model_fat_fsync_alsaedi.timeBounded u w ∧
        model_fat_fsync_alsaedi.time u w ≤ C * model_fat_fsync_alsaedi.size w + C ∧
        model_fat_fsync_alsaedi.Solves u w := by
  open MobilityMatters.Plane MobilityMatters.Assemble.Plane in
  · obtain ⟨C, hC⟩ := run_goal
    let u := alAlgo
    let R := parts_fat_fsync_alsaedi.readings axes_fat_fsync_alsaedi goal_fat_fsync
      (some .touchAllowed)
    have hnoev : ¬ R.events := by
      intro h
      have hh : PlaneScheduler.fsync = PlaneScheduler.async := h.1
      cases hh
    let runAt := Compose.uniformRun axes_fat_fsync_alsaedi goal_fat_fsync R
      (parts_fat_fsync_alsaedi.admitsIdle axes_fat_fsync_alsaedi goal_fat_fsync rfl) u
    have hrunAt (k : ℕ) (hk : 2 ≤ k) : runAt () k = ⟨k, alProg.run k, u.2 k hk⟩ :=
      dite_eq_left (show TeamOk goal_fat_fsync.team k from hk)
    let M := Compose.modelOf axes_fat_fsync_alsaedi goal_fat_fsync R
    refine ⟨u, C, ⟨twoWorld, ?_⟩, ?_⟩
    · change M.admits (runAt () 2) twoWorld
      rw [hrunAt 2 le_rfl]
      rfl
    intro w _
    have hk : 2 ≤ w.val.1 := w.property.1
    have hfat : FatConfig w.val.2.start := w.property.2.1
    have hsize : model_fat_fsync_alsaedi.size w = w.val.1 := by
      change (Finset.univ.image w.val.2.start).card = _
      rw [Finset.card_image_of_injective _ w.property.2.2, Finset.card_univ, Fintype.card_fin]
    have hbound : Compose.TimeBound R (alProg.run w.val.1) w.val (C * w.val.1 + C) := by
      intro h r hr T hE
      have hs : Schedule.IsFSync r.sched := hr.2.1
      have hT := (epochsBetween_fsync_iff (by omega : 0 < w.val.1) hs).mp hE
      obtain ⟨hfree, T', hT', hsee⟩ := hC _ hk w.val.2 hfat r hr
      exact ⟨⟨fun t i _ j _ hij => (hfree t).fatConfig_endpoints.1 i j hij,
        T', by omega, fun i _ j _ hij => hsee i j hij⟩, hfree⟩
    change M.colours (runAt () w.val.1) ≤ 2 ∧ M.timeBounded (runAt () w.val.1) w ∧
      M.time (runAt () w.val.1) w ≤ C * model_fat_fsync_alsaedi.size w + C ∧
      M.Solves (runAt () w.val.1) w
    rw [hrunAt _ hk, hsize]
    simp only [M, Compose.modelOf, ite_eq_right hnoev]
    refine ⟨le_rfl, ⟨_, hbound⟩, ?_, trivial, ?_⟩
    · classical
      rw [Compose.leastBound, dite_eq_left ⟨_, hbound⟩]
      exact Nat.find_min' _ hbound
    · intro h r hinit hs hfr hf
      obtain ⟨hfree, T', -, hsee⟩ := hC _ hk w.val.2 hfat r ⟨hinit, hs, hfr, hf⟩
      exact ⟨⟨fun t => (hfree t).fatConfig_endpoints.1, T', hsee⟩, hfree⟩

end MobilityMatters.Survey.MutualVisibility.FatFsync.Alsaedi
