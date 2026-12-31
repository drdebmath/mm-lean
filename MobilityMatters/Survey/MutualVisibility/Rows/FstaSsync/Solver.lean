module

public import MobilityMatters.Survey.MutualVisibility.Models.FstaSsync
public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.PairSafety
public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.Dynamics
public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.LocalMoves
public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.ProgramRun
public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.ProgramAdmissible

@[expose] public section

/-!
# Mutual visibility, finite state SSYNC non-rigid: a two-state solver ([Bhagat2019Visibility])

Hub task #1860 (part of #920). `two_state_solver_exists`: PROVED.

This supplies a deterministic perpendicular-move program for the goal of
[Bhagat2019Visibility] Theorem 1 (arXiv p. 9) in the uniform model
`model_fsta_ssync`: one team-free program (`model_fsta_ssync.Algo`) that uses at most two
internal states (the survey's colours column counts the states) and meets the goal
(collision-free, eventually every pair mutually visible, positions stationary from some round on:
`StoppedFrom`) on every admitted instance (every team n >= 2, injective start, every admitted
fair SSYNC run, frames re-chosen per Look including reflections, non-rigid moves with
delta = 1).  The rows `obligation_Bhagat2019Visibility_fsta_ssync_0_at_model` and
`obligation_optimal_colours_fsta_ssync_upper_at_model` follow from it (task #920).

The source uses a randomized type-1 move (p. 6) in the cycle-breaking argument of
Lemma 2 (p. 9). This program uses one state, chooses a permissible move from its local view,
and proves progress by a strict decrease in the number of collinear triples after a moving
round. The proof allows all frame choices admitted by the generated model.
-/

namespace MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Plane Classical in
/-- The destination rule of the solver: a rule move (`LocalMove`, `exists_localMove`) on every
finite view.  Assembly of hub task #1860 from its split pieces: `PairSafety` (definitions),
`Dynamics` (#1908), `LocalMoves` (#1909), `ProgramRun` (#1910), `ProgramAdmissible` (#1911).
The resulting program uses one internal state. -/
noncomputable def chosenMove (V : Set P) (p : P) : P :=
  if h : V.Finite then Classical.choose (exists_localMove V p h) else p

open MobilityMatters.Plane in
/-- `chosenMove` follows the rule on every finite view. -/
theorem chosenMove_spec (V : Set P) (p : P) (h : V.Finite) : LocalMove V p (chosenMove V p) := by
  have hc := Classical.choose_spec (exists_localMove V p h)
  simpa [chosenMove, h] using hc

/-- A uniform deterministic program with at most two internal states meets the goal of
`model_fsta_ssync` on every admitted instance. -/
theorem two_state_solver_exists :
    ∃ u : model_fsta_ssync.Algo, ∀ w : model_fsta_ssync.World,
      model_fsta_ssync.admits u w →
        model_fsta_ssync.coloursAt u w ≤ 2 ∧ model_fsta_ssync.Solves u w :=
  ⟨⟨perpendicularProgram chosenMove, perpendicularProgram_admissible chosenMove⟩, fun w hw =>
    ⟨perpendicularProgram_colours chosenMove w,
      perpendicularProgram_solves chosenMove chosenMove_spec
        (fun _ _ _ _ h => localMove_toGlobal h)
        (fun _ _ _ _ h hs hs' => localMove_truncate h hs hs')
        (fun _ _ _ => localMove_insert_self)
        (fun _ pos sched hf h0 hr => perpendicular_trajectory_goal pos sched hf h0 hr)
        (perpendicularProgram_admissible chosenMove) w hw⟩⟩

end MobilityMatters.Survey.MutualVisibility.FstaSsync.Solver
