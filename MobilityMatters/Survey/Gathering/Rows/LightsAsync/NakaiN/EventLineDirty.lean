module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventDirtyBeforeM
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventDirtyAfterS

@[expose] public section

/-!
# Discharge residual SIM moves in the line phase

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Lemmas 22–24, pp. 29–30 | `event_line_dirty` | PROVED |

Composes `dirty_line_clear_s` (EventDirtyBeforeM) with `dirty_line_me_tail` and
`dirty_line_capture` (EventDirtyAfterS). The hypothesis `hn` is part of the fixed contract
and is not needed by the proof.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

theorem event_line_dirty {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (hn : 3 ≤ n) (T : ℕ)
    (hline : OnOneLine (g T)) (hdirty : DirtyColours (g T)) :
    ∃ U ≥ T, GatheredAtRest (g U) ∨ CleanE (g U) := by
  obtain ⟨V, hTV, hlineV, hdirtyV, hnoS⟩ :=
    dirty_line_clear_s hr T hline hdirty (dirty_line_step hr)
  rcases dirty_line_me_tail hr V hlineV hdirtyV hnoS (dirty_line_step hr) with
    ⟨U, hVU, hE⟩ | ⟨W, hVW, q, htarget⟩
  · exact ⟨U, hTV.trans hVU, Or.inr hE⟩
  · obtain ⟨U, hWU, hrest⟩ := dirty_line_capture hr W q htarget
    exact ⟨U, hTV.trans (hVW.trans hWU), Or.inl hrest⟩

end MobilityMatters.Survey.Gathering.NakaiN
