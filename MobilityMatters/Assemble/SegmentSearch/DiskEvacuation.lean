module

public import MobilityMatters.Assemble.SegmentSearch.Model

@[expose] public section

/-!
# Evacuation from the unit disk with segment visibility (task #351, Step 2)

[Kranakis2026Disk] §1.1 (pp. 2–3): two robots start at the centre `O` of the unit disk and follow
speed-at-most-one search trajectories (`Traj`, the model of task #88).  The exit `E` is an unknown
point of the unit circle; it is revealed to both robots at the first instant `τ(E)` at which it lies
on the closed segment joining them (`detTime .all`), after which both go straight to it (they may
leave the disk).  The evacuation time is `T(E) = τ(E) + max_σ ‖p_σ(τ) - E‖`, and an algorithm's cost
is the supremum over the exits.

* `evacTime T x`: the closed formula.  `evacTime_le_of_continuation` justifies it: any speed-one
  continuation of the two robots from their positions at `τ` reaches `x` no earlier than
  `evacTime T x`, so straight travel is optimal and the formula is not a modelling shortcut.
* `modelEvac`: the model, with the shape of #88's `targetModel` (`World` = unit-circle points,
  `Algo = Team 2`, `Solves T x` = the team detects `x`, `cost = evacTime`; the offline optimum is
  `1`, so no normalisation).  The cost is read only on solved worlds (every bound is premised on
  `Solves`).
* (B) the survey's observation: an evacuation algorithm has seen the exit before both robots reach
  it, so every lower bound on the search time at known distance `d = 1` (#88's
  `modelKnown .all 2 1`) is a lower bound on the evacuation time (`evac_needs_of_known_needs`,
  `evac_lb_row_of_known_needs`, the latter in the exact shape of the survey row).

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| [Kranakis2026Disk] §1.1 pp. 2–3 | `evacTime`, `modelEvac` | DEFINED |
| [Kranakis2026Disk] §1.1 (straight travel after detection) | `evacTime_le_of_continuation` | PROVED |
| — (cost bounds detection time) | `detTime_le_evacTime` | PROVED |
| non-vacuity | `modelEvac_nonvacuous` | PROVED |
| survey observation: lb inherited from [Kranakis2026Segment] known-distance search at `d = 1` | `evac_needs_of_known_needs`, `evac_lb_row_of_known_needs` | PROVED (CONDITIONAL: the known-distance search lower bound `RNeeds (modelKnown .all 2 1) r`, row 6 of #88, not yet proved) |
| [Kranakis2026Disk] Thm 2.2 p. 6 (upper `2√3 + π/3`, Algorithm 1) | `obligation_Kranakis2026Disk_two_disk_evacuation_0` (generated; bound to `modelEvac` at the coordinator's 2b) | STATED ONLY |
| [Kranakis2026Disk] Def 3.1, Thm 3.4 (optimal among descending horizontal sweeps) | — | NOT FORMALISED (follow-up if wanted) |
-/

namespace MobilityMatters.Assemble.SegmentSearch

open MobilityMatters.Formalization Set

noncomputable section

/-- The **evacuation time** of the exit `x` for the team `T`: the first detection time plus the
longer of the two straight trips from the robots' positions at that time to `x`. -/
def evacTime (T : Team 2) (x : P) : ℝ :=
  detTime .all T x +
    max ‖(T 0).pos (detTime .all T x) - x‖ ‖(T 1).pos (detTime .all T x) - x‖

/-- The evacuation time is at least the detection time. -/
theorem detTime_le_evacTime (T : Team 2) (x : P) : detTime .all T x ≤ evacTime T x :=
  le_add_of_nonneg_right (le_max_of_le_left (norm_nonneg _))

/-- **Straight travel is optimal**: if, from the detection time on, the two robots continue along
any speed-at-most-one paths `q σ` (starting where `T` left them) and robot `σ` is at `x` at a time
`t σ ≥ τ`, then both are at `x` no earlier than `evacTime T x`. -/
theorem evacTime_le_of_continuation (T : Team 2) (x : P) (q : Fin 2 → ℝ → P)
    (hq : ∀ σ, LipschitzWith 1 (q σ))
    (hτ : ∀ σ, q σ (detTime .all T x) = (T σ).pos (detTime .all T x))
    (t : Fin 2 → ℝ) (hge : ∀ σ, detTime .all T x ≤ t σ) (ht : ∀ σ, q σ (t σ) = x) :
    evacTime T x ≤ max (t 0) (t 1) := by
  set τ := detTime .all T x with hτdef
  have key : ∀ σ, τ + ‖(T σ).pos τ - x‖ ≤ t σ := by
    intro σ
    have h1 : dist (q σ τ) (q σ (t σ)) ≤ dist τ (t σ) := by
      simpa using (hq σ).dist_le_mul τ (t σ)
    rw [hτ σ, ht σ, dist_eq_norm, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (hge σ))] at h1
    linarith
  unfold evacTime
  rw [← hτdef, ← max_add_add_left]
  exact max_le_max (key 0) (key 1)

/-- The **evacuation model** ([Kranakis2026Disk] §1.1): exits on the unit circle, two robots,
cost = evacuation time. -/
def modelEvac (assumptions : Assumptions := []) : Model where
  assumptions := assumptions
  World := {x : P // ‖x‖ = 1}
  Algo := Team 2
  goal T x := Detects .all T x.val
  Solves T x := Detects .all T x.val
  team _ := 0
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  cost T x := evacTime T x.val
  admits _ _ := True

/-- **Non-vacuity**: some team evacuates some exit, and the stationary team misses it. -/
theorem modelEvac_nonvacuous (a : Assumptions) :
    ∃ (T : (modelEvac a).Algo) (x : (modelEvac a).World),
      (modelEvac a).Solves T x ∧ ¬ (modelEvac a).Solves (stationaryTeam 2) x := by
  have h := known_ray_witness Vis.all (d := 1) one_pos
  dsimp only at h
  obtain ⟨T, x, -, hs, -, -, hns⟩ := h
  exact ⟨T, ⟨x.val, x.property⟩, hs, hns⟩

/-- **(B) The inherited lower bound** (the survey's observation): every lower bound on the search
time at known distance `1` with two robots and segment visibility is a lower bound on the
evacuation time. -/
theorem evac_needs_of_known_needs {a a' : Assumptions} {r : ℝ}
    (h : RNeeds (modelKnown .all 2 1 a') r) : RNeeds (modelEvac a) r := by
  intro T hsol ε hε
  obtain ⟨x, hx⟩ := h T (fun x _ => hsol ⟨x.val, x.property⟩ trivial) ε hε
  refine ⟨⟨x.val, x.property⟩, ?_⟩
  have hc : (modelKnown .all 2 1 a').cost T x = detTime .all T x.val := by
    change detTime .all T x.val / 1 = _
    rw [div_one]
  rw [hc] at hx
  exact hx.trans (detTime_le_evacTime T x.val)

/-- **(B) in the shape of the survey row** `obligation_lb_Kranakis2026Segment_two_disk_evacuation_0`
(with `r = 1 + √3 + π/6` at the coordinator's 2b), conditional on the known-distance search bound. -/
theorem evac_lb_row_of_known_needs {a a' : Assumptions} {r : ℝ}
    (h : RNeeds (modelKnown .all 2 1 a') r) :
    ∀ alg : (modelEvac a).Algo, (modelEvac a).agents alg = 2 →
      (∀ w, (modelEvac a).admits alg w → (modelEvac a).Solves alg w) →
      ∀ ε : ℝ, 0 < ε → ∃ w, (modelEvac a).admits alg w ∧ r - ε ≤ (modelEvac a).cost alg w := by
  intro T _ hsol ε hε
  obtain ⟨w, hw⟩ := evac_needs_of_known_needs (a := a) h T hsol ε hε
  exact ⟨w, trivial, hw⟩

end

end MobilityMatters.Assemble.SegmentSearch
