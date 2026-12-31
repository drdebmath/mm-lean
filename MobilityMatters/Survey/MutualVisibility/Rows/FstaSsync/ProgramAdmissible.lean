module

public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.PairSafety
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# The perpendicular program is admitted and uses at most two states

Stub of hub task #1860 (split).  Status: PROVED (hub task #1911).

Admissibility (light constraint FSTA, deterministic/StateBlind, team) and the colour bound of `perpendicularProgram`.

| Source | Lean declaration | Status |
| --- | --- | --- |
| Deterministic design for #1860 (model `model_fsta_ssync`) | `perpendicularProgram_admissible` | PROVED (via `Compose.Parts.uniform_admissible`) |
| Deterministic design for #1860 (model `model_fsta_ssync`) | `perpendicularProgram_colours` | PROVED (the program has `c = 1` state) |
-/

namespace MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-- The program is admitted on every team of the model. -/
theorem perpendicularProgram_admissible (move : Set P → P → P) :
    ∀ k, TeamOk goal_fsta_ssync.team k →
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).admissible k
        ((perpendicularProgram move).run k) := by
  exact Compose.Parts.uniform_admissible parts_fsta_ssync axes_fsta_ssync goal_fsta_ssync rfl
    (perpendicularProgram move)
/-- It uses at most two internal states (it uses one). -/
theorem perpendicularProgram_colours (move : Set P → P → P) (w : model_fsta_ssync.World) :
    model_fsta_ssync.coloursAt ⟨perpendicularProgram move, perpendicularProgram_admissible move⟩ w
      ≤ 2 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hT : TeamOk goal_fsta_ssync.team k := hwf.1
  have hrun : Compose.uniformRun axes_fsta_ssync goal_fsta_ssync
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync)
      (parts_fsta_ssync.admitsIdle axes_fsta_ssync goal_fsta_ssync rfl)
      ⟨perpendicularProgram move, perpendicularProgram_admissible move⟩ () k =
      ⟨k, (perpendicularProgram move).run k, perpendicularProgram_admissible move k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  show (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).colours
      (Compose.uniformRun axes_fsta_ssync goal_fsta_ssync
        (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync)
        (parts_fsta_ssync.admitsIdle axes_fsta_ssync goal_fsta_ssync rfl)
        ⟨perpendicularProgram move, perpendicularProgram_admissible move⟩ () k).2.1.c ≤ 2
  rw [hrun]
  show (perpendicularProgram move).c ≤ 2
  show (1 : ℕ) ≤ 2
  norm_num

end MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver
