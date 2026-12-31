module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13

@[expose] public section

/-!
# An agent that stops is in mode `6` or more

One copy of the transition fact `tr_stop` for the radius-2 algorithm `r2Algo`, shared by the
observation, excursion, settling, joint-phase and frozen-agent files of the variant
`two_radius_2`. Each of those files keeps its old theorem name as a thin application of
`TrStop.tr_stop`.

The proof splits on the mode of `upd m0 v`: modes `0` and `1` answer `.stop` only in the waiting
branch of mode `1`, whose new mode is `6`; modes `2` to `5` answer `.stop` only inside `endObs`,
`signalStep`, `settleStep` and `jointStep`, whose stop cases are `sig_stop`, `settle_stop` and
`js_stop'` (in `Lemmas.Shared.Helpers13`); every other mode is a stopping mode, and `omega`
closes it from the six `m.mode ≠ k` hypotheses.

| Source | Lean name | Status |
|---|---|---|
| `r2Algo` (`TwoRadius2Algo`): an agent that stops is in mode `6` or more | `TrStop.tr_stop` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TrStop

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo

/-- **A stopped agent is in mode `6` or more.** If the transition `tr N m0 v` of any memory `m0`
on any view `v` answers the action `.stop`, its new memory is in a stopping mode (`6` or more).
The cases follow the mode of `upd m0 v`, as in `tr`; the proof is the one previously copied in
each `two_radius_2` handshake file. -/
theorem tr_stop (N : ℕ) (m0 : Mem) (v : View) (h : (tr N m0 v).2 = .stop) :
    6 ≤ (tr N m0 v).1.mode := by
  unfold tr at h ⊢
  generalize upd m0 v = m at h ⊢
  dsimp only at h ⊢
  revert h
  split
  · intro h
    split_ifs at h ⊢
    · simp [startObs] at h
    · revert h; split <;> simp
  · intro h
    split_ifs at h ⊢
    · simp [startObs] at h
    · simp
  · intro h
    split_ifs at h ⊢
    · exact (sig_stop N _ v h).ge
  · intro h; exact (sig_stop N _ v h).ge
  · intro h; exact (settle_stop N _ v h).ge
  · intro h; exact (js_stop' N _ v h).ge
  · intro _
    rename_i x h0 h1 h2 h3 h4 h5
    show 6 ≤ m.mode
    change m.mode ≠ 0 at x
    change m.mode ≠ 1 at h0
    change m.mode ≠ 2 at h1
    change m.mode ≠ 3 at h2
    change m.mode ≠ 4 at h3
    change m.mode ≠ 5 at h4
    omega

end MobilityMatters.Survey.CollisionFreeExploration.TrStop
