module

public import MobilityMatters.Survey.CollaborativeExploration.Shared.WindowAsymptotics

@[expose] public section

/-!
# Collaborative exploration, large teams: the asymptotics of the window bound

[Dereniowski2015Fast] Thm 4.1, p.47-48.  The proofs live in `Shared/WindowAsymptotics.lean` (hub task 5061); this file keeps the names.

| source | Lean name | status |
|---|---|---|
| depth `⌈f n⌉`, `Θ(f)` | `depthOf`, `depthOf_theta` | PROVED (shared) |
| window asymptotics | `window_asymptotics` | PROVED (shared) |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeTeamWindow

open Filter

export MobilityMatters.Survey.CollaborativeExploration.SharedWindow (depthOf wa_le_depthOf wa_depthOf_le wa_one_le wa_key)

/-- `depthOf f = Θ(f)`, eventually (shared proof `SharedWindow.depthOf_theta`). -/
theorem depthOf_theta (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ N1 : ℕ, ∀ n, N1 ≤ n → f n ≤ 2 * (depthOf f n : ℝ) ∧ (depthOf f n : ℝ) ≤ 2 * f n :=
  MobilityMatters.Survey.CollaborativeExploration.SharedWindow.depthOf_theta f hf

/-- The asymptotics of the window bound ([Dereniowski2015Fast] Thm 4.1, p.47-48); the proof is `SharedWindow.window_asymptotics`. -/
theorem window_asymptotics (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (hlog : Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) atTop (nhds 0))
    (c : ℝ) (hc : 1 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ n, N0 ≤ n →
      2 ≤ (n - 1) / depthOf f n ∧
      ∀ T : ℕ,
        ((((n - 1) / depthOf f n : ℕ) : ℝ) / 2) ^ (2 * (depthOf f n - 1)) ≤
          ((⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ : ℕ) : ℝ) ^ 2 *
            ((((n - 1) / depthOf f n : ℕ) : ℝ) / 2 *
              ((⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ : ℕ) : ℝ)) ^ (T - depthOf f n) →
        (1 + 1 / c - ε) * (depthOf f n : ℝ) ≤ (T : ℝ) :=
  MobilityMatters.Survey.CollaborativeExploration.SharedWindow.window_asymptotics f hf hlog c hc ε hε

end MobilityMatters.Survey.CollaborativeExploration.LargeTeamWindow
