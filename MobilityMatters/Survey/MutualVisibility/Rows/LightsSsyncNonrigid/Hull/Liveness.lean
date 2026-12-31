module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.ExtStable
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Quiet
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Progress

@[expose] public section

/-!
# hullProg (hub task #1844, stage 2): all robots stop, mutually visible

Status: PROVED (piece of #1844). New program (#1844), no paper attribution and no row credit
(coordinator ruling 28 Nov 2026).

`liveness` is PROVED from the pieces `ExtStable.ext_stable` (#1932), `Quiet.quiet` (#1933) and
`Progress.progress` (#1934), all proved (submitted; awaiting review/acceptance). Import closure 69
(budget 60), mostly inherited from `Quiet` (65, waiver requested in #1933).

**Proof.** From `ext_stable` the extreme set is constant from some round `T0` and no boundary
robot moves after it; `quiet` gives a round `T ≥ T0` from which no robot moves, so every robot is
stopped from `T` (`stopped_of_quiet`); `progress` gives every robot extreme at `T`, and robots in
convex position see each other (`sees_of_ext`: a robot strictly between two others is in the hull
of the others).

| source | Lean name | status |
|---|---|---|
| all robots stop, mutually visible (new program, #1844) | `liveness` | PROVED |
| robots in convex position see each other | `sees_of_ext` | PROVED |
| a configuration frozen from `T` is stopped from `T` | `stopped_of_quiet` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Liveness

open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- **Robots at extreme points see each other**: a robot strictly between two others lies in the
hull of the others. -/
theorem sees_of_ext {k : ℕ} (c : MobilityMatters.Plane.Config k) (h : ∀ i, ExtIn c i) :
    ∀ i j, i ≠ j → MobilityMatters.Plane.SeesOpaque c i j := by
  intro i j _ l hli hlj hl
  apply h l
  have hi : c i ∈ c '' {m | m ≠ l} := ⟨i, fun h0 => hli h0.symm, rfl⟩
  have hj : c j ∈ c '' {m | m ≠ l} := ⟨j, fun h0 => hlj h0.symm, rfl⟩
  exact segment_subset_convexHull hi hj (openSegment_subset_segment ℝ _ _ hl)

/-- **A configuration frozen from `T` is stopped from `T`.** -/
theorem stopped_of_quiet {k : ℕ} {inst : MobilityMatters.Assemble.Plane.PlaneInstance k}
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (T : ℕ) (hq : ∀ t, T ≤ t → ∀ i, pos e (t + 1) i = pos e t i) (i : Fin k) :
    Survey.MutualVisibility.StoppedFrom (pos e) i T := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => rfl
  | succ t ht ih => exact (hq t ht i).trans ih

theorem liveness : LivenessStmt := by
  intro k inst hk hinj e he
  obtain ⟨T0, hT0⟩ := ExtStable.ext_stable hk hinj e he
  obtain ⟨T, -, hq⟩ := Quiet.quiet hk hinj e he T0 hT0
  exact ⟨T, stopped_of_quiet e T hq, sees_of_ext _ (Progress.progress hk hinj e he T hq)⟩

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Liveness
