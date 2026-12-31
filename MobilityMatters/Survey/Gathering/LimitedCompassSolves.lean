module

public import MobilityMatters.Survey.Gathering.LimitedCompassEvents
public import MobilityMatters.Survey.Gathering.LimitedCompassConnectivity
public import MobilityMatters.Survey.Gathering.LimitedCompassHorizontal
public import MobilityMatters.Survey.Gathering.LimitedCompassVertical
public import MobilityMatters.Survey.Gathering.LimitedCompassProgram
public import MobilityMatters.Survey.Gathering.LimitedCompassGeom
public import MobilityMatters.Survey.Gathering.LimitedCompassDiag
public import MobilityMatters.Survey.Gathering.LimitedCompassRule

@[expose] public section

/-!
# [Flocchini2005Limited] Theorem 4.2: `flAlgo` solves every admitted instance of `model_limited_compass`

Hub task #914 split, piece E (the core).  Every ASYNC event run of `flProg` (stale snapshots,
robots seen while moving, every robot completes infinitely many cycles) from a start whose
visibility graph at radius 1 is connected gathers all robots at one point forever.  Paper §4:
Theorem 4.1 (Lemmas 4.8-4.12, connectivity preserved), Lemma 4.13, Lemma 4.14 (all robots reach
`Right`), Theorem 4.2.  Run handling as in `BhagatCrashOneAxisSolves.lean`.
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassSolves
open MobilityMatters MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models
  MobilityMatters.Survey.Gathering.LimitedCompassProgram

/-!
| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Theorem 4.2, p. 166 | fl_solves | PROVED (known unit V = 1, nonRigid 1: every move reaches its destination; assembled from #1813-#1816) |
-/

open MobilityMatters.Assemble.Plane MobilityMatters.Survey.Gathering.LimitedCompassRun in
private theorem fl_run_gathers {k : ℕ} {F : Multiset MobilityMatters.Plane.P}
    (r : Run k F) (hfr : FramesOK r) (hf : r.Fair)
    (hstart : (MobilityMatters.Survey.Scattering.visibilityGraph 1 (r.posAt 0)).Connected) :
    ∃ T p, (∀ t ≥ T, ∀ i, r.posAt t i = p) ∧
      (∀ x : ℝ, (∀ i, r.posAt 0 i 0 ≤ x) → (∃ i, r.posAt 0 i 0 = x) → p 0 = x) := by
  obtain ⟨T, hx⟩ := horizontal_stabilizes r hfr hf
  obtain ⟨U, _, hu⟩ := vertical_stabilizes r hfr hf hx
  obtain ⟨p, hp⟩ := stationary_connected_gathers r hfr hf hu (visibility_connected r hfr hf hstart U)
  refine ⟨U, p, hp, ?_⟩
  rintro x hbound ⟨i, hi⟩
  simpa only [hp U le_rfl i] using (right_axis_preserved r hfr hbound U).2 i hi

theorem fl_solves (w : model_limited_compass.World) : model_limited_compass.Solves flAlgo w := by
  change (MobilityMatters.Assemble.Plane.Compose.modelOf axes_limited_compass goal_limited_compass
      (parts_limited_compass.readings axes_limited_compass goal_limited_compass)).Solves
    (MobilityMatters.Assemble.Plane.Compose.uniformRun axes_limited_compass goal_limited_compass
      (parts_limited_compass.readings axes_limited_compass goal_limited_compass)
      (parts_limited_compass.admitsIdle axes_limited_compass goal_limited_compass rfl)
      flAlgo () w.1.1) w
  have hrun : MobilityMatters.Assemble.Plane.Compose.uniformRun axes_limited_compass goal_limited_compass
      (parts_limited_compass.readings axes_limited_compass goal_limited_compass)
      (parts_limited_compass.admitsIdle axes_limited_compass goal_limited_compass rfl)
      flAlgo () w.1.1 = ⟨w.1.1, flProg.run w.1.1, flAlgo.2 w.1.1 w.2.1⟩ := by
    unfold MobilityMatters.Assemble.Plane.Compose.uniformRun
    exact dite_eq_left w.2.1
  rw [hrun]
  refine ⟨rfl, ?_⟩
  rw [ite_eq_left (show (parts_limited_compass.readings axes_limited_compass
    goal_limited_compass).events from ⟨rfl, rfl⟩)]
  intro h r d hadm
  obtain ⟨hinit, hfr, hfault, hfair, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadm
  have hz : d.crashed.ncard ≤ 0 := hfault.2
  have hno : d.crashed = ∅ := (Set.ncard_eq_zero hfault.1).mp (Nat.le_zero.mp hz)
  have hfair' : r.Fair := fun i T =>
    hfair i (by simp [hno]) (MobilityMatters.Assemble.Plane.PlaneEventRun.not_halts (MobilityMatters.Assemble.Plane.PlaneAlgo.noHalt_of_axes _ rfl) r i) T
  have hw := (MobilityMatters.Assemble.Plane.Compose.Parts.wellFormed_iff parts_limited_compass axes_limited_compass
    goal_limited_compass w.1).mp w.2
  have hstart : (MobilityMatters.Survey.Scattering.visibilityGraph 1 w.1.2.start).Connected := hw.2.2.2
  have hr0 : r.posAt 0 = w.1.2.start := by
    cases h
    funext i
    change ((r.c₀ i).1.1 : MobilityMatters.Plane.P) = _
    rw [hinit]
    rfl
  have hc : (MobilityMatters.Survey.Scattering.visibilityGraph 1 (r.posAt 0)).Connected :=
    hr0 ▸ hstart
  obtain ⟨T, p, hp, _⟩ := fl_run_gathers r hfr hfair' hc
  exact ⟨T, p, hp⟩

end MobilityMatters.Survey.Gathering.LimitedCompassSolves
